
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
 * A table written by hand, whose run ends on its own input, and types that read and write a value as it is. So the
 * layer alone is held here, whatever the package's flows are and whichever framework hands it a request: what a
 * request makes of the input, and what each way of resting makes of the reply.
 */
const HAND = {
  flow: "f",
  start: "s",
  run: async (input) => new $.Ended("f", "end", "Said", input),
  content: "text",
  query: [["label", true, false], ["n", false, true]],
  plain: new Map([["Said", "text"]]),
  fails: new Set(["Failed"]),
  quiet: new Set(["f/quiet"]),
};
const AS_IS = { read: (j) => j, write: (value) => value };
const TYPES = {
  inputs: new Map(["f/s", "f/quiet", "f/loud", "f/open"].map((key) => [key, AS_IS])),
  endings: new Map([["f/end/Said", AS_IS], ["f/end/Failed", AS_IS]]),
  outputs: new Map(),
  provided: new Map(),
};

/** What the layer replies to a request of plain text or of JSON, with its body as text. */
async function hand(sent, table = {}) {
  const body = typeof sent.body === "string" ? ENCODER.encode(sent.body) : sent.body;
  const got = await whole.serve({ ...HAND, ...table }, { contentType: sent.type, accept: sent.accept, query: new URLSearchParams(sent.query ?? ""), body: async () => body }, TYPES);
  // The body as its bytes say: a byte order mark is kept.
  return { status: got.status, type: got.type, allow: got.allow, text: got.body === null ? null : new TextDecoder("utf-8", { ignoreBOM: true }).decode(got.body) };
}

const asText = (body, query = "label=x", more = {}) => ({ type: "text/plain", body, query, ...more });
const asJson = (body, more = {}) => ({ type: "application/json", body, ...more });

/** A refusal of the layer's: its status, where, of what kind, and what it says. */
function turned(got, status, kind, where, message) {
  assert.deepEqual([got.status, got.type, got.allow], [status, "application/json", null], got.text);
  const detail = $.parseJson(got.text).get("detail");
  assert.equal(detail.length, 1);
  assert.deepEqual([detail[0].get("type"), detail[0].get("loc")], [kind, where], got.text);
  if (message instanceof RegExp) assert.match(detail[0].get("msg"), message);
  else assert.equal(detail[0].get("msg"), message);
}

test("the layer: the Accept header says text or JSON when it names one of them, and the request's own type says otherwise", async () => {
  const text = { status: 200, type: "text/plain; charset=utf-8", allow: null, text: "a" };
  const json = { status: 200, type: "application/json", allow: null, text: '{"case":"Said","ended":"end","value":{"text":"a"}}' };
  for (const accept of ["text/plain", "text/*", "TEXT/Plain", " text/plain ;q=0.5", "text/*;q=0.1, image/png", "image/png,text/plain"]) {
    assert.deepEqual(await hand(asJson('{"text":"a"}', { accept })), text, accept);
  }
  for (const accept of ["application/json", "application/*", "Application/JSON; q=0.2", "image/png, application/*;q=0.1"]) {
    assert.deepEqual((await hand(asText("a", "label=x", { accept }))).type, "application/json", accept);
    assert.deepEqual(await hand(asJson('{"text":"a"}', { accept })), json, accept);
  }
  for (const accept of [undefined, null, "", "*/*", "text/html", "text/plain, application/json", "application/*, text/*", "textual/plain", "text/plainer"]) {
    assert.deepEqual(await hand(asJson('{"text":"a"}', { accept })), json, String(accept));
    assert.deepEqual((await hand(asText("a", "label=x", { accept }))).type, "text/plain; charset=utf-8", String(accept));
  }
});

test("the layer: a reply of plain text is the field's own bytes, and an ending with no such field is JSON", async () => {
  assert.equal((await hand(asText("a\nb"))).text, "a\nb");
  assert.equal((await hand(asText(""))).text, "");
  const other = await hand(asText("a"), { run: async (given) => new $.Ended("f", "end", "Failed", given) });
  assert.deepEqual(other, { status: 400, type: "application/json", allow: null, text: '{"case":"Failed","ended":"end","value":{"label":"x","n":null,"text":"a"}}' });
});

test("the layer: a body of plain text loses one final newline, and no more", async () => {
  for (const [body, text] of [["a", "a"], ["a\n", "a"], ["a\n\n", "a\n"], ["\n", ""], ["", ""], ["a\r\n", "a\r"], ["\na", "\na"]]) {
    assert.equal((await hand(asText(body))).text, text, JSON.stringify(body));
  }
});

test("the layer: a byte order mark is a character of the text, and no JSON starts with one", async () => {
  assert.equal((await hand(asText(Uint8Array.of(0xef, 0xbb, 0xbf, 0x61)))).text, "\ufeffa");
  turned(await hand(asJson(Uint8Array.of(0xef, 0xbb, 0xbf, 0x7b, 0x7d))), 422, "json_invalid", ["body"], /^it isn't JSON the flow can read: /);
  turned(await hand(asText(Uint8Array.of(0x61, 0xff))), 422, "string_unicode", ["body"], "the body isn't UTF-8");
});

test("the layer: a query parameter fills its field, given twice it is its last, and a needed one is needed", async () => {
  const whole_ = async (query) => (await hand(asText("a", query, { accept: "application/json" }))).text;
  assert.equal(await whole_("label=x"), '{"case":"Said","ended":"end","value":{"label":"x","n":null,"text":"a"}}');
  assert.equal(await whole_("label=x&label=y&n=1&n=[1.50,null]"), '{"case":"Said","ended":"end","value":{"label":"y","n":[1.5,null],"text":"a"}}');
  assert.equal(await whole_("label=&n=null&other=1"), '{"case":"Said","ended":"end","value":{"label":"","n":null,"text":"a"}}');
  assert.equal(await whole_("label=%7B&n=%22%7B%22"), '{"case":"Said","ended":"end","value":{"label":"{","n":"{","text":"a"}}');
  turned(await hand(asText("a", "")), 422, "missing", ["query", "label"], "Field required");
  turned(await hand(asText("a", "n=1&Label=x")), 422, "missing", ["query", "label"], "Field required");
  turned(await hand(asText("a", "label=x&n=%7B")), 422, "json_invalid", ["query", "n"], /^it isn't JSON the flow can read: /);
  turned(await hand(asText("a", "label=x&n=1&n=")), 422, "json_invalid", ["query", "n"], /^it isn't JSON the flow can read: /);
  turned(await hand(asText("a", "label=x&n=1e10000")), 422, "json_invalid", ["query", "n"], /exponent/);
  // A request of JSON holds every field in its body, and its query fills none.
  assert.equal((await hand(asJson('{"text":"a"}', { query: "label=x&n=%7B" }))).text, '{"case":"Said","ended":"end","value":{"text":"a"}}');
});

test("the layer: a content type the operation doesn't take is 415, and says which it takes", async () => {
  turned(await hand({ type: "text/html", body: "a" }), 415, "content_type", ["header", "content-type"], "the operation takes application/json or text/plain, and this is text/html");
  turned(await hand({ type: undefined, body: "a" }), 415, "content_type", ["header", "content-type"], "the operation takes application/json or text/plain, and this is not said");
  turned(await hand(asText("a"), { content: null }), 415, "content_type", ["header", "content-type"], "the operation takes application/json, and this is text/plain");
  assert.equal((await hand({ type: " Text/Plain ; charset=utf-8", body: "a", query: "label=x" })).text, "a");
  assert.equal((await hand({ type: "APPLICATION/JSON;x=y", body: '{"text":"a"}', accept: "text/plain" })).text, "a");
});

test("the layer: a number of more than 4,300 digits or with an exponent of five is refused unread, and one in text is not", async () => {
  const seven = "7".repeat(4301);
  for (const body of [`{"x":${seven}}`, `[-${seven}]`, `[1,${seven} ]`, `["\\"",${seven}]`, `[${seven}]`]) {
    turned(await hand(asJson(body)), 422, "json_invalid", ["body"], "it isn't JSON the flow can read: a whole number has more than 4300 digits, which is too many for a request");
  }
  turned(await hand(asText("a", `label=x&n=${seven}`)), 422, "json_invalid", ["query", "n"], /4300 digits/);
  // A number with a fraction or an exponent is no whole number as it is written, and is kept as it was written.
  for (const body of [`[${seven.slice(1)}]`, `[0.${seven}]`, `[${seven}.5]`, `[${seven}e1]`, `[${seven}E-1]`, `[0.${"7".repeat(100000)}]`, `["${seven}"]`, `["\\"${seven}"]`, `{"${seven}":1}`, `[${"1,".repeat(5000)}1]`]) {
    assert.equal((await hand(asJson(body))).status, 200, body.slice(0, 20));
  }
  for (const body of ["[1e10000]", "[1E+10000]", "[1e-10000]", '["\\"",1e99999]']) turned(await hand(asJson(body)), 422, "json_invalid", ["body"], /exponent is too large/);
  for (const body of ["[1e9999]", "[1e-9999]", '["1e10000"]', "[true,false,1e9999]"]) assert.equal((await hand(asJson(body))).status, 200, body);
});

test("the layer: each way a run rests is its own status, and the rest is written", async () => {
  const input = '{"text":"a"}';
  const rests = [
    [(given) => new $.Ended("f", "end", "Said", given), 200, "application/json", `{"case":"Said","ended":"end","value":${input}}`],
    [(given) => new $.Ended("f", "end", "Failed", given), 400, "application/json", `{"case":"Failed","ended":"end","value":${input}}`],
    [(given) => new $.HandedOff("f", "quiet", given), 204, null, null],
    [(given) => new $.HandedOff("f", "loud", given), 202, "application/json", `{"handedOff":"loud","input":${input}}`],
    [() => new $.Waiting("f", "open"), 202, "application/json", '{"waiting":"open"}'],
    [(given) => new $.Unanswered("f", "open", given), 501, "application/json", `{"input":${input},"unanswered":"open"}`],
  ];
  for (const [rest, status, type, text] of rests) {
    assert.deepEqual(await hand(asJson(input), { run: async (given) => rest(given) }), { status, type, allow: null, text });
  }
});

test("the layer: what the library refuses is 422, a body nobody wrote is 501 and names its node, and a fault is a fault", async () => {
  const broken = await hand(asJson("{}"), { run: async () => { throw new $.ContractBroken("f", "judge", null, null); } });
  turned(broken, 422, "value_error", ["body"], "f, node judge: the output isn't what the node promises for its input");
  const unwritten = await hand(asJson("{}"), { run: async () => { throw new $.NoBody("judge", "f"); } });
  turned(unwritten, 501, "not_implemented", [], "judge of f has no body yet");
  const types = { ...TYPES, inputs: new Map([["f/s", { read: () => { throw new $.Refused("expected something else"); } }]]) };
  const sent = { contentType: "application/json", accept: undefined, query: new URLSearchParams(""), body: async () => ENCODER.encode("{}") };
  const refused_ = await whole.serve(HAND, sent, types);
  assert.equal(DECODER.decode(refused_.body), '{"detail":[{"loc":["body"],"msg":"expected something else","type":"value_error"}]}');
  assert.equal(refused_.status, 422);
  await assert.rejects(hand(asJson("{}"), { run: async () => { throw new TypeError("a fault of the body's own"); } }), TypeError);
});

/**
 * The API, held to the cases Lean derived from its flows' run fixtures: what is sent, the status, and the body, byte
 * for byte. Then held where no case reaches: to the requests it must refuse.
 */
function api(name, operations) {
  const fixture = $.parseJson(readFileSync(new URL(`./fixtures/api/${name}.json`, import.meta.url), "utf8"));
  const cases = fixture.get("cases");
  const paths = $.parseJson(DECODER.decode(DOCUMENT)).get("paths");
  // What every language's API refuses, whatever its flows mean. An operation with no case has these too.
  const refusals = fixture.get("refusals");
  test("api: what every API refuses, each with its status", async () => {
    assert.ok(Array.isArray(refusals) && refusals.length > 0, "the fixture has no refusal");
    for (const held of refusals) {
      const init = { headers: held.get("contentType") === null ? {} : { "content-type": held.get("contentType") } };
      if (held.get("method") !== "GET") init.body = ENCODER.encode(held.get("body"));
      const got = await call(held.get("method"), held.get("path"), init);
      assert.equal(BigInt(got.status), held.get("status").whole(), `${held.get("name")}: ${DECODER.decode(got.bytes)}`);
    }
  });
  assert.deepEqual(Object.keys(operations).sort(), [...paths.keys()].sort());
  for (const [path, spec] of Object.entries(operations)) {
    if (cases.some((held) => held.get("path") === path)) continue;
    // Lean derived no case: the flow needs a body or a provided interface, and its runs had answers the API hasn't.
    // So the operation is held to the library itself, on each input of the flow's own runs.
    const runs = $.parseJson(readFileSync(new URL(`./fixtures/${spec.flow}/run.json`, import.meta.url), "utf8")).get("cases");
    test(`api ${path}: with no case of Lean's, each run's input rests as the library says, and an unwritten body is 501`, async () => {
      assert.ok(runs.length > 0, "the flow has no run to take an input from");
      for (const run of runs) {
        let rest = null;
        let unwritten = null;
        try {
          rest = await spec.run(codec.inputs.get(`${spec.flow}/${spec.start}`).read(run.get("in")));
        } catch (fault) {
          if (!(fault instanceof $.NoBody)) throw fault;
          unwritten = fault;
        }
        const got = await call("POST", path, { headers: { "content-type": "application/json" }, body: ENCODER.encode($.writeJson(run.get("in"))) });
        if (unwritten !== null) {
          assert.ok(unwritten.message.includes(unwritten.node) && unwritten.node !== "");
          refused(got, 501, []);
          assert.deepEqual([jsonOf(got).get("detail")[0].get("type"), jsonOf(got).get("detail")[0].get("msg")], ["not_implemented", unwritten.message]);
        } else {
          assert.ok([200, 202, 204, 400, 501].includes(got.status), `${got.status}: ${DECODER.decode(got.bytes)}`);
          if (got.status !== 204) assert.equal(DECODER.decode(got.bytes), $.writeJson($.restToJson(codec, rest)));
        }
      }
    });
  }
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
    // A flow may be named for any of these, and then its path is described.
    for (const path of ["/", "/no-such-path-as-this", "/openapi.json/", "/openapi", "/docs", "//openapi.json", "/%2Fopenapi.json", "/OPENAPI.JSON"].filter((each) => !paths.has(each))) {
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
      for (const other of near.filter((each) => !paths.has(each))) word(await call("POST", other, { headers: json, body: ENCODER.encode("{}") }), 404, "Not Found");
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
    test(`api ${path}: a number of more than 4,300 digits is refused unread`, async () => {
      for (const body of [`[${"7".repeat(4301)}]`, `{"no such field as this":-${"7".repeat(4301)}}`]) {
        const got = await call("POST", path, { headers: json, body: ENCODER.encode(body) });
        refused(got, 422, ["body"]);
        assert.match(jsonOf(got).get("detail")[0].get("msg"), /4300 digits/, body.slice(0, 20));
      }
      const got = await call("POST", path, { headers: json, body: ENCODER.encode(`["${"7".repeat(4301)}",${"7".repeat(4300)}]`) });
      if (got.status === 422) assert.doesNotMatch(jsonOf(got).get("detail")[0].get("msg"), /4300 digits/);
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
