// The runtime, held where no fixture of Lean's reaches: how deep JSON goes, how large a number's exponent is, how
// long an operation takes on a long input, what a body and a provided interface may give, and the answers the
// runtime has of its own. Each limit is Lean's, measured from Lean.
import assert from "node:assert/strict";
import test from "node:test";

import * as $ from "../src/runtime.js";

/** What `work` gives, having taken less than `limit` milliseconds. */
function within(limit, work) {
  const start = performance.now();
  const out = work();
  const took = performance.now() - start;
  assert.ok(took < limit, `took ${Math.round(took)} ms, and ${limit} ms is allowed`);
  return out;
}

const nested = {
  array: (depth) => "[".repeat(depth) + "]".repeat(depth),
  object: (depth) => '{"a":'.repeat(depth) + "1" + "}".repeat(depth),
};

for (const [kind, text] of Object.entries(nested)) {
  for (const depth of [3000, 10000]) {
    test(`JSON: an ${kind} ${depth} deep is read and written`, () => {
      assert.equal($.writeJson($.parseJson(text(depth))), text(depth));
      assert.equal($.Json.of(text(depth)).text, text(depth));
    });
  }
  test(`JSON: an ${kind} 10001 deep is refused, as Lean refuses it`, () => {
    assert.throws(() => $.parseJson(text(10001)), $.Refused);
    assert.throws(() => $.parseJson(text(200000)), $.Refused);
    assert.equal($.Json.parse(text(10001)), null);
  });
  test(`JSON: an ${kind} 10001 deep that was built, not read, is written`, () => {
    let held = kind === "array" ? [] : new $.Num(1n, 0n);
    for (let at = kind === "array" ? 1 : 0; at < 10001; at += 1) held = kind === "array" ? [held] : new Map([["a", held]]);
    assert.equal($.writeJson(held), text(10001));
  });
}

for (const text of ["0e100001", "1e100001", "1.5e100001", "0.1e100001", "1e+100001", "1E100001", "0e999999999999", "1e1000000000", "-1e100001"]) {
  test(`JSON: the number ${text} is refused for its exponent, at once`, () => {
    within(1000, () => assert.throws(() => $.parseJson(text), $.Refused));
    within(1000, () => assert.throws(() => $.parseJson(`[${text}]`), $.Refused));
    assert.equal($.numberOf(text), null);
    assert.equal($.Json.parse(text), null);
  });
}

test("JSON: an exponent of 100000 is read, however it is written", () => {
  assert.equal($.writeJson($.parseJson("1e100000")), "1" + "0".repeat(100000));
  assert.equal($.writeJson($.parseJson("1e0100000")), "1" + "0".repeat(100000));
  assert.equal($.writeJson($.parseJson("10e+100000")), "10" + "0".repeat(100000));
  assert.equal($.writeJson($.parseJson("0e100000")), "0");
});

test("JSON: a number is kept as it was written, and ten to its exponent is made only when something asks", () => {
  // The work is held here, not the time: no number of an unread field is ever multiplied out.
  const read = $.parseJson(`{"text":"a","x":[${Array(2000).fill("1e9999").join(",")}],"y":[25e3,1.50e1,-7E+100000,0e77]}`);
  for (const held of read.get("x")) assert.deepEqual([held.mantissa, held.exponent], [1n, -9999n]);
  assert.deepEqual(read.get("y").map((held) => [held.mantissa, held.exponent]), [[25n, -3n], [150n, 1n], [-7n, -100000n], [0n, -77n]]);
  // Asked for, each is the number it was before: as a whole number, as a float, and as its text.
  assert.equal(read.get("x")[0].whole(), 10n ** 9999n);
  assert.deepEqual(read.get("y").slice(0, 2).map((held) => held.whole()), [25000n, 15n]);
  assert.equal(read.get("y")[3].whole(), 0n);
  assert.equal($.intCodec.read($.parseJson("1.5e3")), 1500n);
  assert.equal($.writeJson($.parseJson("[1.5e3,-25e2,1e0,120e-1,0e5,1.0e1]")), "[1500,-2500,1,12,0,10]");
  assert.equal($.writeJson($.parseJson("1e9999")), "1" + "0".repeat(9999));
  assert.equal($.writeJson($.parseJson("-12.5e9999")), "-125" + "0".repeat(9998));
  assert.equal($.float64Codec.read($.parseJson("1e3")), 1000);
  assert.equal($.float64Codec.read($.parseJson("-1.5e300")), -1.5e300);
  assert.equal($.float64Codec.read($.parseJson("17976931348623157e292")), Number.MAX_VALUE);
  assert.equal($.float32Codec.read($.parseJson("1e10")), Math.fround(1e10));
  for (const text of ["1e309", "1e400", "1e401", "-1e9999", "1e100000"]) {
    assert.throws(() => $.float64Codec.read($.parseJson(text)), $.Refused, text);
    assert.throws(() => $.float32Codec.read($.parseJson(text)), $.Refused, text);
  }
  assert.equal($.Json.of("[1e3, 1000]").text, "[1000,1000]");
});

test("JSON: a negative exponent has no limit, and costs nothing it needn't", () => {
  for (const text of ["1e-999999", "1e-5000000", "1e-1000000000", "-25e-99999999999999999999999"]) {
    const read = within(1000, () => $.parseJson(text));
    const written = within(1000, () => $.writeJson(read));
    assert.ok(written.length < 60, written.slice(0, 80));
    assert.equal($.writeJson($.parseJson(written)), written);
    within(1000, () => assert.throws(() => $.intCodec.read(read), $.Refused));
    assert.ok(Object.is(within(1000, () => $.float64Codec.read(read)), text.startsWith("-") ? -0 : 0));
    assert.ok(Object.is(within(1000, () => $.float32Codec.read(read)), text.startsWith("-") ? -0 : 0));
  }
  assert.equal($.writeJson($.parseJson("1e-999999")), "0.0000000001e-999989");
  assert.equal($.writeJson($.parseJson("-25e-99999999999999999999999")), "-0.00000000025e-99999999999999999999988");
  assert.equal($.intCodec.read($.parseJson("0e-99999999999999999999999")), 0n);
  assert.equal($.intCodec.read($.parseJson("100e-2")), 1n);
  assert.equal($.intCodec.read($.parseJson("1.0")), 1n);
  assert.equal($.float64Codec.read($.parseJson("5e-324")), 5e-324);
  assert.equal($.float64Codec.read($.parseJson("2.4703282292062328e-324")), 5e-324);
  assert.equal($.float64Codec.read($.parseJson("2.4703282292062327e-324")), 0);
});

test("a long run of spaces inside a text costs trim nothing", () => {
  const text = "a" + " ".repeat(400000) + "a";
  assert.equal(within(1000, () => $.trim(text)), text);
  assert.equal(within(1000, () => $.trim(" ".repeat(400000) + "a" + " ".repeat(400000) + "a" + " ".repeat(400000))).length, 400002);
  assert.equal($.trim(" \t\r\n a b \n\r\t "), "a b");
  assert.equal($.trim(" \t\r\n"), "");
  assert.equal($.trim(""), "");
  assert.equal($.trim("\u00a0a\u00a0"), "\u00a0a\u00a0");
});

test("a long run of zeros inside a number costs writing it nothing", () => {
  const text = "1." + "0".repeat(200000) + "1";
  assert.equal(within(2000, () => $.writeJson($.parseJson(text))), text);
  assert.equal($.writeJson($.parseJson("1.500")), "1.5");
  assert.equal($.writeJson($.parseJson("100.0")), "100");
  assert.equal($.writeJson($.parseJson("0.10e-3")), "0.0001");
});

test("a long text costs each reader of text, and each operation on text, nothing", () => {
  const digits = "9".repeat(400000);
  const readers = [
    ["a duration", () => $.Duration.parse("PT" + digits + "X")],
    ["a decimal", () => $.Decimal.parse(digits + ".x")],
    ["a date", () => $.PlainDate.parse(digits)],
    ["a time", () => $.PlainTime.parse("12:00:00." + digits)],
    ["an instant", () => $.Instant.parse("2026-01-01T00:00:00." + digits + "Z")],
    ["a whole number", () => $.parseWhole(digits + "x")],
    ["a uuid", () => $.parseUuid(digits)],
    ["a uri", () => $.parseUri("a" + digits)],
    ["hex", () => $.fromHex(digits + "g")],
    ["Base64", () => $.fromBase64("A".repeat(400001))],
    ["JSON", () => $.Json.parse('"' + " ".repeat(400000))],
    ["a number", () => $.numberOf("1e-" + digits + "x")],
  ];
  for (const [name, read] of readers) assert.equal(within(1000, read), null, name);
  const text = "aB ".repeat(130000) + "😀";
  assert.equal(within(1000, () => $.sizeText(text)), 390001n);
  assert.equal(within(1000, () => $.upper(text)).length, text.length);
  assert.equal(within(1000, () => $.lower(text)).length, text.length);
  assert.equal(within(1000, () => $.chars(text)).length, 390001);
  assert.equal(within(1000, () => $.sliceText(text, 390000n, 390001n)), "😀");
  assert.equal(within(1000, () => $.indexOfText(text, "😀")), 390000n);
  assert.equal(within(1000, () => $.split(text, " ")).length, 130001);
  assert.equal(within(1000, () => $.replaceText(text, " ", "")).length, 260002);
  assert.equal(within(1000, () => $.writeJson($.parseJson($.writeJson(text)))).length, text.length + 2);
  assert.equal(within(1000, () => $.toBase64($.fromBase64("AAAA".repeat(100000)))).length, 400000);
  assert.equal(within(1000, () => $.toHex($.fromHex("0f".repeat(200000)))).length, 400000);
  assert.equal(within(2000, () => String($.Decimal.of(digits + "." + digits))).length, 800001);
});

/** A map or a set made one element at a time, as the flow language says: the meaning the fast ones must keep. */
function oneByOne(items) {
  let out = new Set();
  for (const item of items) out = $.add(out, item);
  return out;
}

test("a set, a map and a list without copies are made in one pass, and are what one element at a time gives", () => {
  let seed = 7;
  const next = (below) => (seed = (seed * 1103515245 + 12345) & 0x7fffffff) % below;
  for (let round = 0; round < 40; round += 1) {
    const numbers = Array.from({ length: next(40) }, () => BigInt(next(25) - 12));
    const texts = Array.from({ length: next(40) }, () => ["a", "B", "é", "😀", "\uffff", "", "ab"][next(7)]);
    const days = numbers.map((number) => new $.PlainDate(number));
    for (const items of [numbers, texts, days]) {
      assert.ok($.equal($.toSet(items), oneByOne(items)));
      assert.deepEqual([...$.toSet(items)], [...oneByOne(items)]);
      const half = items.slice(0, items.length >> 1);
      assert.deepEqual([...$.union($.toSet(half), $.toSet(items))], [...oneByOne(items)]);
      assert.deepEqual([...$.union($.toSet(items), $.toSet(half))], [...oneByOne(items)]);
      assert.deepEqual([...$.intersect($.toSet(items), $.toSet(half))], [...oneByOne(half)]);
      let slow = new Map();
      items.forEach((key, at) => (slow = $.put(slow, key, BigInt(at))));
      const fast = $.toMap(items.map((key, at) => ({ key, value: BigInt(at) })));
      assert.deepEqual([...fast], [...slow]);
      const kept = [];
      for (const item of items) if (!kept.some((other) => $.equal(other, item))) kept.push(item);
      assert.deepEqual($.distinct(items), kept);
    }
  }
  class Pair {
    constructor(first, second) {
      this.first = first;
      this.second = second;
      Object.freeze(this);
    }
  }
  class Other extends Pair {}
  const d = (text) => $.Decimal.of(text);
  const mixed = [
    new Pair(1n, "a"), new Pair(1n, "a"), new Other(1n, "a"), new Pair(1n, null), new Pair(1n, new $.Some(null)), new Pair(1n, null),
    [d("1.0")], [d("1.00")], [d("1.0")], [0], [-0], [NaN], [NaN], [0], [Uint8Array.of(1, 2)], [Uint8Array.of(1, 2)], [Uint8Array.of(1)],
    new Pair("1", 1n), new Pair(1n, "1"), [[1n], [2n]], [[1n, 2n]], [[1n], [2n]], new Pair("a,b", "c"), new Pair("a", "b,c"), [true], ["true"],
  ];
  const kept = [];
  for (const item of mixed) if (!kept.some((other) => $.equal(other, item))) kept.push(item);
  assert.equal(kept.length, 19);
  assert.deepEqual($.distinct(mixed), kept);
});

test("20,000 elements cost a set, a map, a list without copies and their JSON nothing", () => {
  const numbers = Array.from({ length: 20000 }, (_, at) => BigInt((at * 7919) % 20011));
  const set = within(1000, () => $.toSet(numbers));
  assert.equal(set.size, 20000);
  const moved = numbers.map((number) => number + 5n);
  const either = new Set([...numbers, ...moved]).size;
  assert.equal(within(1000, () => $.union(set, $.toSet(moved))).size, either);
  assert.equal(within(1000, () => $.intersect(set, $.toSet(moved))).size, 40000 - either);
  assert.equal(within(1000, () => $.toMap(numbers.map((key) => ({ key, value: key })))).size, 20000);
  assert.equal(within(1000, () => $.distinct([...numbers, ...numbers])).length, 20000);
  assert.equal(within(1000, () => $.distinct(numbers.map((number) => [number, String(number)]))).length, 20000);
  const written = "[" + numbers.join(",") + "]";
  assert.equal(within(1000, () => $.setOf($.intCodec).read($.parseJson(written))).size, 20000);
  const pairs = "[" + numbers.map((number) => `{"key":${number},"value":true}`).join(",") + "]";
  assert.equal(within(1000, () => $.mapOf($.intCodec, $.boolCodec, false).read($.parseJson(pairs))).size, 20000);
  assert.throws(() => $.setOf($.intCodec).read($.parseJson("[3,1,2,1]")), $.Refused);
  assert.throws(() => $.mapOf($.intCodec, $.boolCodec, false).read($.parseJson('[{"key":1,"value":true},{"key":1.0,"value":false}]')), $.Refused);
  assert.deepEqual([...$.setOf($.intCodec).read($.parseJson("[3,1,2]"))], [1n, 2n, 3n]);
});

test("inflate grows what it gives, and has no answer past its limit", () => {
  const zeros = new Uint8Array(1 << 20);
  const stream = $.deflate(zeros);
  assert.ok(stream.length < 20000);
  const back = $.inflate(stream);
  assert.ok(back instanceof Uint8Array && back.length === zeros.length && back.every((byte) => byte === 0));
  assert.equal($.INFLATE_LIMIT, 64 * 1024 * 1024);
  assert.equal($.inflate(stream, 1 << 20).length, 1 << 20);
  assert.throws(() => $.inflate(stream, (1 << 20) - 1), $.NoAnswer);
  assert.throws(() => $.inflate(stream, 1000), $.NoAnswer);
  assert.equal($.inflate(stream.slice(0, stream.length - 1)), null);
  const small = Uint8Array.from("the cat sat on the mat, the cat sat on the mat", (letter) => letter.charCodeAt(0));
  assert.deepEqual($.inflate($.deflate(small)), small);
});

class Local {
  constructor(fields) {
    this.date = fields.date;
    this.time = fields.time;
  }
}

test("a zone is a name as IANA writes one: an offset, an abbreviation or another case is none", () => {
  const moment = $.Instant.of("2021-07-01T12:00:00Z");
  const [day, time] = [$.PlainDate.of("2021-07-01"), $.PlainTime.of("12:00:00")];
  for (const zone of ["+01:00", "-05:30", "+0100", "america/new_york", "AMERICA/NEW_YORK", "America/new_york", "EST", "EST5EDT", "utc", "GMT", "Z", "", "Nowhere/Nothing", "asia/kolkata", "America/New_York "]) {
    assert.equal($.zoneToLocal(Local, moment, zone), null, zone);
    assert.equal($.zoneToInstantEarlier(day, time, zone), null, zone);
    assert.equal($.zoneToInstantLater(day, time, zone), null, zone);
  }
  const local = (zone) => String($.zoneToLocal(Local, moment, zone)?.time);
  assert.equal(local("UTC"), "12:00:00");
  assert.equal(local("America/New_York"), "08:00:00");
  assert.equal(local("Asia/Kolkata"), "17:30:00");
  assert.equal(local("Asia/Calcutta"), "17:30:00");
  assert.equal(local("Europe/Kyiv"), "15:00:00");
  assert.equal(local("America/Argentina/Buenos_Aires"), "09:00:00");
  assert.equal(local("Etc/GMT+1"), "11:00:00");
  assert.equal(String($.zoneToInstantEarlier(day, time, "Asia/Kolkata")), "2021-07-01T06:30:00Z");
});

test("a regular expression is JavaScript's, in Unicode mode", () => {
  assert.equal($.regexReplace("(b)", "abc", "[$1|$&|$$]"), "a[b|b|$]c");
  assert.equal($.regexReplace(".", "a😀", "x"), "xx");
  assert.throws(() => $.regexMatches("(", "x"), $.NoAnswer);
  assert.throws(() => $.regexReplace("(?P<n>a)", "a", "b"), $.NoAnswer);
});

/** A flow of one node, as a flow's module gives one. */
function one(node) {
  const done = { ends: true, waits: false, value: (output) => output, make: (value) => value, edges: [] };
  return {
    name: "f", start: "n", bounds: new Map(), standard: () => ({}), bodies: () => ({ n: node.body }),
    nodes: new Map([["n", { out: () => ({ is: () => true }), ensures: () => true, which: () => "Done", cases: new Map([["Done", done]]), ...node }]]),
  };
}

test("a provided interface answers at once: a promise is a TypeError, not an answer", async () => {
  const flow = one({ kind: "function", run: (input, provided) => (provided.isEven(input) ? "even" : "odd") });
  assert.equal((await $.run(flow, 3n, { provided: { isEven: (number) => number % 2n === 0n } })).value, "odd");
  await assert.rejects($.run(flow, 3n, { provided: { isEven: async (number) => number % 2n === 0n } }), (fault) => fault instanceof TypeError && fault.message.includes("isEven"));
  const frozen = Object.freeze({ isEven: (number) => number % 2n === 0n });
  assert.equal((await $.run(flow, 4n, { provided: frozen })).value, "even");
  assert.equal((await $.run({ ...flow, standard: () => frozen }, 4n)).value, "even");
  class Answers {
    isEven() {
      return Promise.resolve(false);
    }
  }
  await assert.rejects($.run(flow, 3n, { provided: new Answers() }), TypeError);
  await assert.rejects($.run(flow, 3n, { provided: {} }), TypeError);
});

test("a body answers with a case, or with null for no answer: undefined is a TypeError, and no body is NoBody", async () => {
  const flow = (body) => one({ kind: "effect", key: "n", body });
  assert.ok((await $.run(flow(() => null), 1n)) instanceof $.Unanswered);
  assert.ok((await $.run(flow(async () => null), 1n)) instanceof $.Unanswered);
  assert.equal((await $.run(flow(async () => "yes"), 1n)).value, "yes");
  await assert.rejects($.run(flow(() => undefined), 1n), (fault) => fault instanceof TypeError && fault.message.includes("n of f"));
  await assert.rejects($.run(flow(() => {}), 1n), TypeError);
  const none = () => {
    throw new $.NoBody("n", "f");
  };
  await assert.rejects($.run(flow(none), 1n), (fault) => fault instanceof $.NoBody && fault.message === "n of f has no body yet" && fault.node === "n" && fault.flow === "f");
  assert.ok((await $.run(flow(none), 1n, { supplied: { n: () => null } })) instanceof $.Unanswered);
});

test("an output is compared as its codec writes it: one text however it was made, and two texts for two values", () => {
  class Price {
    constructor(fields) {
      this.amount = fields.amount;
      this.note = fields.note ?? null;
      this.zeta = fields.zeta;
      Object.freeze(this);
    }
  }
  const type = $.recordOf(Price, [["amount", "amount", $.decimalCodec], ["note", "note", $.optionalOf($.textCodec)], ["zeta", "zeta", $.intCodec]]);
  const given = (value) => $.writeJson(type.write(value));
  const asked = (text) => $.writeJson($.parseJson(text));
  // A record's fields, in whatever order the body gave them and the example wrote them.
  assert.equal(given(new Price({ zeta: 1n, note: "n", amount: $.Decimal.of("1.50") })), asked('{"note": "n", "zeta": 1, "amount": "1.50"}'));
  assert.equal(asked('{"zeta":1,"amount":"1.50","note":"n"}'), asked('{"amount":"1.50","note":"n","zeta":1}'));
  // An optional that is absent is null, whether the body left it out or gave null.
  assert.equal(given(new Price({ amount: new $.Decimal(2n, 0n), zeta: 1n })), asked('{"amount":"2","note":null,"zeta":1}'));
  assert.equal(given(new Price({ amount: new $.Decimal(2n, 0n), note: null, zeta: 1n })), asked('{"amount":"2","note":null,"zeta":1}'));
  assert.notEqual(given(new Price({ amount: new $.Decimal(2n, 0n), zeta: 1n })), asked('{"amount":"2","note":"","zeta":1}'));
  // A decimal's zeros are part of the value: 1.5 and 1.50 are two.
  assert.notEqual(given(new Price({ amount: $.Decimal.of("1.50"), zeta: 1n })), asked('{"amount":"1.5","note":null,"zeta":1}'));
  assert.equal(given(new Price({ amount: new $.Decimal(150n, 2n), zeta: 1n })), asked('{"amount":"1.50","note":null,"zeta":1}'));
  // A whole number is one text, however an example wrote it.
  assert.equal(asked('{"zeta":1.0}'), asked('{"zeta":1}'));
});
