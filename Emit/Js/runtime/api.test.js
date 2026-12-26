
const ENCODER = new TextEncoder();
const DECODER = new TextDecoder();
const DOCUMENT = readFileSync(new URL("../src/openapi.json", import.meta.url));

/** A reply's JSON, read as the package reads JSON. */
function jsonOf(got) {
  return $.parseJson(DECODER.decode(got.bytes));
}

/** A refusal says what is wrong in the shape the description calls a Problem, and never as a stack trace. */
function refused(got, status, where) {
  assert.equal(got.status, status, DECODER.decode(got.bytes));
  assert.equal(got.headers.get("content-type"), "application/json");
  const detail = jsonOf(got).get("detail");
  assert.ok(Array.isArray(detail) && detail.length === 1, DECODER.decode(got.bytes));
  assert.deepEqual([...detail[0].keys()].sort(), ["loc", "msg", "type"]);
  assert.notEqual(detail[0].get("msg"), "");
  assert.doesNotMatch(detail[0].get("msg"), /\n\s+at /);
  if (where !== undefined) assert.deepEqual(detail[0].get("loc"), where);
}

/** A reply that only says a word: there is no such path, or the path has no such method. */
function word(got, status, detail) {
  assert.equal(got.status, status, DECODER.decode(got.bytes));
  assert.equal(got.headers.get("content-type"), "application/json");
  assert.equal(DECODER.decode(got.bytes), `{"detail":"${detail}"}`);
}

/**
 * The API, held to the cases Lean derived from its flows' run fixtures: what is sent, the status, and the body, byte
 * for byte. Then held where no case reaches: to the requests it must refuse.
 */
function api(name) {
  const cases = $.parseJson(readFileSync(new URL(`./fixtures/api/${name}.json`, import.meta.url), "utf8")).get("cases");
  const paths = $.parseJson(DECODER.decode(DOCUMENT)).get("paths");
  for (const held of cases) {
    test(`api: ${held.get("name")}`, async () => {
      const headers = { "content-type": held.get("contentType") };
      if (held.get("accept") !== null) headers.accept = held.get("accept");
      const query = new URLSearchParams([...held.get("query")]).toString();
      const got = await call("POST", held.get("path") + (query === "" ? "" : `?${query}`), { headers, body: ENCODER.encode(held.get("body")) });
      assert.equal(BigInt(got.status), held.get("status").whole(), DECODER.decode(got.bytes));
      if (held.has("plain")) {
        assert.equal(got.headers.get("content-type"), "text/plain; charset=utf-8");
        assert.deepEqual(got.bytes, ENCODER.encode(held.get("plain")));
      } else if (held.has("json")) {
        assert.equal(got.headers.get("content-type"), "application/json");
        assert.equal(DECODER.decode(got.bytes), $.writeJson(held.get("json")));
      } else {
        assert.equal(got.bytes.length, 0);
        assert.equal(got.headers.get("content-type"), null);
      }
    });
  }
  test("api: the description served is the one generated, byte for byte", async () => {
    const got = await call("GET", "/openapi.json");
    assert.equal(got.status, 200);
    assert.equal(got.headers.get("content-type"), "application/json");
    assert.deepEqual(got.bytes, new Uint8Array(DOCUMENT));
    const head = await call("HEAD", "/openapi.json");
    assert.deepEqual([head.status, head.bytes.length], [200, 0]);
    for (const method of ["POST", "PUT", "DELETE", "PATCH"]) {
      const other = await call(method, "/openapi.json", { headers: { "content-type": "application/json" }, body: ENCODER.encode("{}") });
      word(other, 405, "Method Not Allowed");
      assert.equal(other.headers.get("allow"), "GET, HEAD");
    }
  });
  test("api: a path that isn't described is not found", async () => {
    for (const path of ["/", "/no-such-path-as-this", "/openapi.json/", "/openapi", "/docs", "//openapi.json", "/%2Fopenapi.json", "/OPENAPI.JSON"]) {
      for (const method of ["GET", "POST"]) {
        const got = await call(method, path, method === "POST" ? { headers: { "content-type": "application/json" }, body: ENCODER.encode("{}") } : {});
        word(got, 404, "Not Found");
      }
    }
  });
  for (const [path, item] of paths) {
    const takesText = item.get("post").get("requestBody").get("content").has("text/plain");
    const json = { "content-type": "application/json" };
    test(`api ${path}: only POST is allowed`, async () => {
      for (const method of ["GET", "PUT", "DELETE", "PATCH", "OPTIONS"]) {
        const got = await call(method, path, method === "GET" ? {} : { headers: json, body: ENCODER.encode("{}") });
        word(got, 405, "Method Not Allowed");
        assert.equal(got.headers.get("allow"), "POST");
      }
      const head = await call("HEAD", path);
      assert.deepEqual([head.status, head.bytes.length, head.headers.get("allow")], [405, 0, "POST"]);
    });
    test(`api ${path}: a path that is nearly it is not found`, async () => {
      const near = [`${path}/`, `/${path}`, `${path}%2F`, `${path}/%2F`, `${path}%2Fmore`, `${path}/more`, `${path}%00`, `${path}%`, `${path};a=b`];
      if (path.toUpperCase() !== path) near.push(path.toUpperCase());
      for (const other of near) word(await call("POST", other, { headers: json, body: ENCODER.encode("{}") }), 404, "Not Found");
    });
    test(`api ${path}: a body of another content type is refused`, async () => {
      for (const kind of ["application/x-www-form-urlencoded", "application/jsonx", "text/json", "application/problem+json", "multipart/form-data; boundary=x",
        ...(takesText ? [] : ["text/plain"])]) {
        refused(await call("POST", path, { headers: { "content-type": kind }, body: ENCODER.encode("a=b") }), 415, ["header", "content-type"]);
      }
      refused(await call("POST", path, { body: ENCODER.encode("{}") }), 415, ["header", "content-type"]);
      refused(await call("POST", path), 415, ["header", "content-type"]);
    });
    test(`api ${path}: a content type is taken whatever its case and its parameters`, async () => {
      for (const kind of ["Application/JSON", "application/json; charset=utf-8", " application/json ;x=y"]) {
        const got = await call("POST", path, { headers: { "content-type": kind }, body: ENCODER.encode("{") });
        refused(got, 422, ["body"]);
      }
    });
    test(`api ${path}: a body that is no JSON is refused`, async () => {
      const bodies = [ENCODER.encode("{"), Uint8Array.of(0xff), new Uint8Array(0), ENCODER.encode('{"a":1,"a":2}'), ENCODER.encode("\ufeff{}"),
        ENCODER.encode("[".repeat(10001) + "]".repeat(10001)), ENCODER.encode("[1e2000000]"), ENCODER.encode("{} {}"), ENCODER.encode("NaN")];
      for (const body of bodies) refused(await call("POST", path, { headers: json, body }), 422, ["body"]);
    });
    test(`api ${path}: a number with an exponent of five digits is refused unread, and text that looks like one is not`, async () => {
      for (const body of ["[1e10000]", "[1E+10000]", "[1e-10000]", '{"a":[{"b":0.5e00001}]}', "[1e2000000]", '["\\"",1e99999]']) {
        const got = await call("POST", path, { headers: json, body: ENCODER.encode(body) });
        refused(got, 422, ["body"]);
        assert.match(jsonOf(got).get("detail")[0].get("msg"), /exponent/, body);
      }
      for (const body of ['["1e10000"]', '["\\"1e10000"]', '{"e10000":1e9999}', "[true,false,1e9999]"]) {
        const got = await call("POST", path, { headers: json, body: ENCODER.encode(body) });
        if (got.status === 422) assert.doesNotMatch(jsonOf(got).get("detail")[0].get("msg"), /exponent/, body);
      }
    });
    test(`api ${path}: JSON that isn't the flow's input is refused`, async () => {
      for (const body of ['"no such input as this"', "[[]]", '{"no such field as this":{"x":[1e400]}}']) {
        const got = await call("POST", path, { headers: json, body: ENCODER.encode(body) });
        // An input every field of which may be left out takes an object of fields it doesn't know.
        if (got.status !== 422) assert.ok(body.startsWith("{"), `${body}: ${got.status}`);
        else refused(got, 422, ["body"]);
      }
    });
    if (takesText) {
      test(`api ${path}: text that isn't UTF-8 is refused`, async () => {
        refused(await call("POST", path, { headers: { "content-type": "text/plain" }, body: Uint8Array.of(0x61, 0xff) }), 422, ["body"]);
      });
      for (const parameter of item.get("post").get("parameters") ?? []) {
        if (parameter.get("schema").get("type") === "string" && !parameter.get("schema").has("pattern") && !parameter.get("schema").has("format")) continue;
        test(`api ${path}: the query's ${parameter.get("name")} that isn't JSON is refused, and named`, async () => {
          const got = await call("POST", `${path}?${new URLSearchParams([[parameter.get("name"), "{"]])}`,
            { headers: { "content-type": "text/plain" }, body: ENCODER.encode("text") });
          if (got.status === 422) refused(got, 422);
          else assert.fail(`${got.status}: ${DECODER.decode(got.bytes)}`);
        });
      }
    }
  }
}
