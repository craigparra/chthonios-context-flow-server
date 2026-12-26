
/** Sends a request to the application in this process, and gives the reply whole. */
async function call(method, path, init = {}) {
  const got = await app.request(path, { method, headers: init.headers, body: init.body });
  return { status: got.status, headers: got.headers, bytes: new Uint8Array(await got.arrayBuffer()) };
}

test("hono: the application is the module's default, as a platform that serves a module takes it", () => {
  assert.equal(whole.default, app);
  assert.equal(typeof app.fetch, "function");
});

test("hono: served on Node, a request arrives and its reply is the same bytes", async () => {
  const server = await new Promise((resolve) => {
    const one = serve({ fetch: app.fetch, port: 0, hostname: "127.0.0.1" }, () => resolve(one));
  });
  try {
    const base = `http://127.0.0.1:${server.address().port}`;
    const served = await fetch(`${base}/openapi.json`);
    const direct = await call("GET", "/openapi.json");
    assert.equal(served.status, 200);
    assert.deepEqual(new Uint8Array(await served.arrayBuffer()), direct.bytes);
    const refusedBody = await fetch(`${base}${PATH}`, { method: "POST", headers: { "content-type": "application/json" }, body: "{" });
    assert.equal(refusedBody.status, 422);
    const same = await call("POST", PATH, { headers: { "content-type": "application/json" }, body: "{" });
    assert.deepEqual(new Uint8Array(await refusedBody.arrayBuffer()), same.bytes);
    const missing = await fetch(`${base}${PATH}%2F`, { method: "POST", headers: { "content-type": "application/json" }, body: "{}" });
    assert.equal(missing.status, 404);
    await missing.arrayBuffer();
  } finally {
    server.close();
  }
});

test("hono: a fault is written where whoever runs the application reads, and the reply holds nothing of it", async (t) => {
  const logged = t.mock.method(console, "error", () => {});
  const fault = new Error("a fault that holds what no reply may: /srv/secret");
  const body = new ReadableStream({
    pull(controller) {
      controller.error(fault);
    },
  });
  const got = await app.request(PATH, { method: "POST", headers: { "content-type": "application/json" }, body, duplex: "half" });
  assert.deepEqual([got.status, got.headers.get("content-type"), await got.text()], [500, "application/json", '{"detail":"Internal Server Error"}']);
  assert.deepEqual(logged.mock.calls.map((each) => each.arguments), [[fault]]);
});

test("hono: mounted under a prefix in another application it answers there, and what it doesn't know is not found", async () => {
  const outer = new Hono();
  outer.route("/one", app);
  outer.get("/after", (c) => c.text("the host's own"));
  const described_ = await outer.request("/one/openapi.json");
  assert.deepEqual(new Uint8Array(await described_.arrayBuffer()), (await call("GET", "/openapi.json")).bytes);
  const refusedBody = await outer.request(`/one${PATH}`, { method: "POST", headers: { "content-type": "application/json" }, body: "{" });
  assert.equal(refusedBody.status, 422);
  const after_ = await outer.request("/after");
  assert.deepEqual([after_.status, await after_.text()], [200, "the host's own"]);
  assert.equal((await outer.request("/openapi.json")).status, 404);
});
