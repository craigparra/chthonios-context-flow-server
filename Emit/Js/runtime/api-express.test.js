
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

test("express: an application that read the body's bytes first is given them, and one that parsed it is told", async () => {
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
    assert.equal(parsed.status, 500);
    assert.equal(await parsed.text(), '{"detail":"Internal Server Error"}');
    const raw = await fetch(`${at}/raw${PATH}`, { method: "POST", headers: json, body: "{" });
    assert.equal(raw.status, 422);
    await raw.arrayBuffer();
    const large = await fetch(`${at}/raw${PATH}`, { method: "POST", headers: json, body: " ".repeat(65) });
    assert.equal(large.status, 413);
    await large.arrayBuffer();
  } finally {
    first.closeAllConnections();
    first.close();
  }
});
