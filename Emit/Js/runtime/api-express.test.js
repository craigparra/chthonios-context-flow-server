
let server;
let base;

before(async () => {
  server = createApp().listen(0, "127.0.0.1");
  await once(server, "listening");
  base = `http://127.0.0.1:${server.address().port}`;
});

after(() => {
  server.closeAllConnections();
  server.close();
});

/** Sends a request to the application, served on a port of the machine's choosing, and gives the reply whole. */
async function call(method, path, init = {}) {
  const got = await fetch(base + path, { method, headers: init.headers, body: init.body, redirect: "manual" });
  return { status: got.status, headers: got.headers, bytes: new Uint8Array(await got.arrayBuffer()) };
}

test("express: the application says nothing of what serves it", async () => {
  const got = await call("GET", "/openapi.json");
  assert.equal(got.headers.get("x-powered-by"), null);
});

test("express: a reply says its length, and a reply to HEAD says the length it has no body for", async () => {
  const got = await call("GET", "/openapi.json");
  const head = await call("HEAD", "/openapi.json");
  assert.deepEqual([got.headers.get("content-length"), head.headers.get("content-length"), head.bytes.length], [String(got.bytes.length), String(got.bytes.length), 0]);
  const other = await call("HEAD", PATH);
  assert.deepEqual([other.status, other.headers.get("content-length")], [405, String('{"detail":"Method Not Allowed"}'.length)]);
});

test("express: an application that read the body's bytes first is given them, and one that parsed it is told", async (t) => {
  const logged = t.mock.method(console, "error", () => {});
  const outer = express();
  // Express writes a fault it answers itself to standard error, unless it is told this is a test.
  outer.set("env", "test");
  const first = await new Promise((resolve) => {
    const one = outer.listen(0, "127.0.0.1", () => resolve(one));
  });
  try {
    outer.use("/raw", express.raw({ type: "*/*", limit: 64 }), createApp());
    outer.use("/parsed", express.json(), createApp());
    const at = `http://127.0.0.1:${first.address().port}`;
    const json = { "content-type": "application/json" };
    const small = await fetch(`${at}/raw/no-such-path-as-this`, { method: "POST", headers: json, body: "{}" });
    assert.equal(small.status, 404);
    await small.arrayBuffer();
    const parsed = await fetch(`${at}/parsed${PATH}`, { method: "POST", headers: json, body: "{}" });
    // The fault is written where whoever runs the application reads, and the reply holds nothing of it.
    assert.deepEqual([parsed.status, parsed.headers.get("content-type"), await parsed.text()], [500, "application/json", '{"detail":"Internal Server Error"}']);
    assert.equal(logged.mock.calls.length, 1);
    assert.match(logged.mock.calls[0].arguments[0].message, /^something read the request's body before the API did, and kept no bytes: mount the API before any body parser but express\.raw$/);
    logged.mock.resetCalls();
    const raw = await fetch(`${at}/raw${PATH}`, { method: "POST", headers: json, body: "{" });
    assert.equal(raw.status, 422);
    await raw.arrayBuffer();
    const large = await fetch(`${at}/raw${PATH}`, { method: "POST", headers: json, body: " ".repeat(65) });
    assert.equal(large.status, 413);
    await large.arrayBuffer();
    assert.equal(logged.mock.calls.length, 0, "only a fault is written");
  } finally {
    first.closeAllConnections();
    first.close();
  }
});

/** An application of the test's own, listening, with what it was given mounted in it. */
async function hosting(t, mount) {
  const outer = express();
  outer.set("env", "test");
  mount(outer);
  const host = await new Promise((resolve) => {
    const one = outer.listen(0, "127.0.0.1", () => resolve(one));
  });
  t.after(() => {
    host.closeAllConnections();
    host.close();
  });
  return `http://127.0.0.1:${host.address().port}`;
}

test("express: a fault after the reply has begun is left to the application it is mounted in, as the fault it was", async (t) => {
  const logged = t.mock.method(console, "error", () => {});
  const seen = [];
  const at = await hosting(t, (outer) => {
    const begin = (req, res, next) => {
      res.writeHead(200, { "content-type": "text/plain" });
      next();
    };
    // eslint-disable-next-line no-unused-vars
    outer.use("/begun", express.json(), begin, createApp(), (fault, req, res, next) => {
      seen.push(fault);
      res.end("ended by the host");
    });
  });
  const got = await fetch(`${at}/begun${PATH}`, { method: "POST", headers: { "content-type": "application/json" }, body: "{}" });
  assert.deepEqual([got.status, await got.text()], [200, "ended by the host"]);
  assert.equal(seen.length, 1);
  assert.match(seen[0].message, /^something read the request's body before the API did/);
  assert.deepEqual(logged.mock.calls.map((each) => each.arguments[0]), seen);
});

test("express: at the root of another application it ends every request, unless it is told to let what it doesn't know fall through", async (t) => {
  const json = { "content-type": "application/json" };
  const last = await hosting(t, (outer) => {
    outer.use(createApp());
    outer.get("/after", (req, res) => res.send("the host's own"));
  });
  const hidden = await fetch(`${last}/after`);
  assert.deepEqual([hidden.status, await hidden.text()], [404, '{"detail":"Not Found"}']);
  const through = await hosting(t, (outer) => {
    outer.use(createApp({ fallthrough: true }));
    outer.get("/after", (req, res) => res.send("the host's own"));
    outer.use((req, res) => res.status(404).send("the host's own 404"));
  });
  const reached = await fetch(`${through}/after`);
  assert.deepEqual([reached.status, await reached.text()], [200, "the host's own"]);
  const unknown = await fetch(`${through}/no-such-path-as-this`, { method: "POST", headers: json, body: "{}" });
  assert.deepEqual([unknown.status, await unknown.text()], [404, "the host's own 404"]);
  // What it does know is still its own: the description, a route, and a route's other methods.
  const described_ = await fetch(`${through}/openapi.json`);
  assert.deepEqual(new Uint8Array(await described_.arrayBuffer()), (await call("GET", "/openapi.json")).bytes);
  const refusedBody = await fetch(`${through}${PATH}`, { method: "POST", headers: json, body: "{" });
  assert.equal(refusedBody.status, 422);
  await refusedBody.arrayBuffer();
  const method = await fetch(`${through}${PATH}`);
  assert.deepEqual([method.status, method.headers.get("allow"), await method.text()], [405, "POST", '{"detail":"Method Not Allowed"}']);
});

test("express: mounted under a prefix it answers there, and the application's other routes are its own", async (t) => {
  const at = await hosting(t, (outer) => {
    outer.use("/one", createApp());
    outer.use("/two", createApp());
    outer.get("/after", (req, res) => res.send("the host's own"));
  });
  for (const prefix of ["/one", "/two"]) {
    const got = await fetch(`${at}${prefix}/openapi.json`);
    assert.deepEqual(new Uint8Array(await got.arrayBuffer()), (await call("GET", "/openapi.json")).bytes);
    const missing = await fetch(`${at}${prefix}/no-such-path-as-this`);
    assert.deepEqual([missing.status, await missing.text()], [404, '{"detail":"Not Found"}']);
  }
  const after_ = await fetch(`${at}/after`);
  assert.deepEqual([after_.status, await after_.text()], [200, "the host's own"]);
});
