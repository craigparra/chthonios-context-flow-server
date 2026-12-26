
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
