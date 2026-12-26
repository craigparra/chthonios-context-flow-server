// Two golden JavaScript packages in one application, each under a path of its own. tools/test_emitted_js.sh runs
// this in a container, with each package copied to /tmp/<package> and what it names installed there.
import assert from "node:assert/strict";
import { once } from "node:events";
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import test from "node:test";

const described = (name) => new Uint8Array(readFileSync(`/tmp/${name}/src/openapi.json`));
const bytesOf = async (got) => new Uint8Array(await got.arrayBuffer());
const json = { "content-type": "application/json" };

/** An Express application of the test's own, listening, with what it was given mounted in it. */
async function hosting(t, mount) {
  const outer = createRequire("/tmp/fading-echo-express/")("express")();
  mount(outer);
  const host = outer.listen(0, "127.0.0.1");
  await once(host, "listening");
  t.after(() => {
    host.closeAllConnections();
    host.close();
  });
  return `http://127.0.0.1:${host.address().port}`;
}

test("the two descriptions are not one", () => {
  assert.notDeepEqual(described("fading-echo-express"), described("order"));
  assert.notDeepEqual(described("fading-echo-hono"), described("loan-approval"));
});

test("express: two packages, each under its own path, both answer, each with its own description", async (t) => {
  const echo = await import("/tmp/fading-echo-express/src/api-express.js");
  const order = await import("/tmp/order/src/api-express.js");
  const at = await hosting(t, (outer) => {
    outer.use("/echo", echo.createApp());
    outer.use("/order", order.createApp());
  });
  assert.deepEqual(await bytesOf(await fetch(`${at}/echo/openapi.json`)), described("fading-echo-express"));
  assert.deepEqual(await bytesOf(await fetch(`${at}/order/openapi.json`)), described("order"));
  const said = await fetch(`${at}/echo/echo-text`, { method: "POST", headers: { "content-type": "text/plain" }, body: "a b" });
  assert.equal(said.status, 200);
  await said.arrayBuffer();
  const refused = await fetch(`${at}/order/order-total`, { method: "POST", headers: json, body: "{" });
  assert.equal(refused.status, 422);
  await refused.arrayBuffer();
  for (const path of ["/echo/order-total", "/order/echo-text", "/openapi.json", "/echo-text"]) {
    const got = await fetch(`${at}${path}`, { method: "POST", headers: json, body: "{}" });
    assert.equal(got.status, 404, path);
    await got.arrayBuffer();
  }
});

test("express: at the root, the first ends every request, and with fallthrough it lets the second answer its own", async (t) => {
  const echo = await import("/tmp/fading-echo-express/src/api-express.js");
  const order = await import("/tmp/order/src/api-express.js");
  const first = await hosting(t, (outer) => {
    outer.use(echo.createApp());
    outer.use(order.createApp());
  });
  const hidden = await fetch(`${first}/order-total`, { method: "POST", headers: json, body: "{" });
  assert.deepEqual([hidden.status, await hidden.text()], [404, '{"detail":"Not Found"}']);
  const through = await hosting(t, (outer) => {
    outer.use(echo.createApp({ fallthrough: true }));
    outer.use(order.createApp());
  });
  const reached = await fetch(`${through}/order-total`, { method: "POST", headers: json, body: "{" });
  assert.equal(reached.status, 422);
  await reached.arrayBuffer();
  // Both have /openapi.json, and at one root only the first's is served: so each is given a path of its own.
  assert.deepEqual(await bytesOf(await fetch(`${through}/openapi.json`)), described("fading-echo-express"));
});

test("hono: two packages, each under its own path, both answer, each with its own description", async () => {
  const { Hono } = createRequire("/tmp/fading-echo-hono/")("hono");
  const echo = await import("/tmp/fading-echo-hono/src/api-hono.js");
  const loan = await import("/tmp/loan-approval/src/api-hono.js");
  const outer = new Hono();
  outer.route("/echo", echo.app);
  outer.route("/loan", loan.app);
  assert.deepEqual(await bytesOf(await outer.request("/echo/openapi.json")), described("fading-echo-hono"));
  assert.deepEqual(await bytesOf(await outer.request("/loan/openapi.json")), described("loan-approval"));
  const said = await outer.request("/echo/echo-text", { method: "POST", headers: { "content-type": "text/plain" }, body: "a b" });
  assert.equal(said.status, 200);
  const refused = await outer.request("/loan/loan-approval", { method: "POST", headers: json, body: "{" });
  assert.equal(refused.status, 422);
  for (const path of ["/echo/loan-approval", "/loan/echo-text", "/openapi.json", "/echo-text"]) {
    assert.equal((await outer.request(path, { method: "POST", headers: json, body: "{}" })).status, 404, path);
  }
});

test("hono: at one root both answer, and the description served is the first's alone", async () => {
  const { Hono } = createRequire("/tmp/fading-echo-hono/")("hono");
  const echo = await import("/tmp/fading-echo-hono/src/api-hono.js");
  const loan = await import("/tmp/loan-approval/src/api-hono.js");
  const outer = new Hono();
  outer.route("/", echo.app);
  outer.route("/", loan.app);
  assert.equal((await outer.request("/loan-approval", { method: "POST", headers: json, body: "{" })).status, 422);
  assert.deepEqual(await bytesOf(await outer.request("/openapi.json")), described("fading-echo-hono"));
});
