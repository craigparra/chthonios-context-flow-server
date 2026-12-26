
const ENCODER = new TextEncoder();
const DECODER = new TextDecoder();
const ROOT = fileURLToPath(new URL("..", import.meta.url));

function joined(parts) {
  const all = new Uint8Array(parts.reduce((size, part) => size + part.length, 0));
  let at = 0;
  for (const part of parts) {
    all.set(part, at);
    at += part.length;
  }
  return all;
}

/** Calls a command in this process, with streams of its own. `stdin` is text, bytes, or null for none. */
async function call(entry, args, stdin) {
  const out = [];
  const err = [];
  let read = false;
  const code = await entry([...args], {
    stdin: async () => {
      read = true;
      return typeof stdin === "string" ? ENCODER.encode(stdin) : stdin ?? new Uint8Array(0);
    },
    stdout: async (bytes) => {
      out.push(bytes);
    },
    stderr: async (bytes) => {
      err.push(bytes);
    },
  });
  return { code, out: DECODER.decode(joined(out)), err: DECODER.decode(joined(err)), read };
}

/** What a command writes for a case: the ending's plain field, the rest as Lean writes it, or nothing. */
function written(held) {
  if (held.has("plain")) return `${held.get("plain")}\n`;
  if (held.has("json")) return `${$.writeJson(held.get("json"))}\n`;
  return "";
}

/** A fault is said in a line or two, and never as a stack trace. */
function said(err) {
  assert.notEqual(err, "");
  assert.doesNotMatch(err, /^\s+at /m);
  assert.ok(!err.includes("\u0000"), "what stands in for an argument is said");
}

/**
 * A table written by hand, whose run ends on its own input, and types that read and write a value as it is. So the
 * layer alone is held here, whatever the package's flows are: what the arguments make of the input, and what each
 * way of resting makes of the exit code.
 */
const HAND = {
  name: "hand",
  flow: "f",
  start: "s",
  run: async (input) => new $.Ended("f", "end", "Said", input),
  record: true,
  content: "text",
  switches: [
    { field: "on", name: "on", kind: "flag", required: false },
    { field: "label", name: "label", kind: "text", required: true },
    { field: "n", name: "n", kind: "json", required: false },
  ],
  plain: new Map(),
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

function hand(args, stdin, table = {}) {
  return call((argv, io) => cli.command({ ...HAND, ...table }, argv, io, TYPES), args, stdin);
}

/** The input the arguments made, as the run was given it. */
async function made(args, stdin, table = {}) {
  const got = await hand(args, stdin, table);
  assert.deepEqual([got.code, got.err], [0, ""], JSON.stringify(args));
  assert.ok(got.out.endsWith("\n") && !got.out.endsWith("\n\n"));
  const j = $.parseJson(got.out);
  assert.deepEqual([j.get("ended"), j.get("case")], ["end", "Said"]);
  return $.writeJson(j.get("value"));
}

/** The arguments are wrong: 2, the usage and what is wrong, and nothing read. */
async function mistaken(args, table = {}) {
  const got = await hand(args, "{", table);
  assert.deepEqual([got.code, got.out, got.read], [2, "", false], JSON.stringify(args));
  said(got.err);
  assert.ok(got.err.startsWith("usage: hand ") && got.err.includes("\nhand: error: "), got.err);
  return got.err;
}

test("the layer: a switch that is on or off is on, off, or not given, and the last of two says which", async () => {
  assert.equal(await made(["--label=x", "--on", "a"], null), '{"label":"x","n":null,"on":true,"text":"a"}');
  assert.equal(await made(["--label=x", "--no-on", "a"], null), '{"label":"x","n":null,"on":false,"text":"a"}');
  assert.equal(await made(["--label=x", "a"], null), '{"label":"x","n":null,"on":null,"text":"a"}');
  assert.equal(await made(["--on", "--label=x", "--no-on", "a"], null), '{"label":"x","n":null,"on":false,"text":"a"}');
  assert.equal(await made(["--no-on", "--label=x", "--on", "a"], null), '{"label":"x","n":null,"on":true,"text":"a"}');
  for (const args of [["--label=x", "--on=true", "a"], ["--label=x", "--no-on=1", "a"], ["--label=x", "--no-label", "a"], ["--label=x", "--no-n", "a"]]) await mistaken(args);
});

test("the layer: a switch of text is its text, and one of JSON is read as JSON", async () => {
  assert.equal(await made(["--label", "null", "--n", "null", "a"], null), '{"label":"null","n":null,"on":null,"text":"a"}');
  assert.equal(await made(["--label=", "--n=[1.50,{\"b\":1,\"a\":2}]", "a"], null), '{"label":"","n":[1.5,{"a":2,"b":1}],"on":null,"text":"a"}');
  const got = await hand(["--label=x", "--n={", "a"], null);
  assert.deepEqual([got.code, got.out], [3, ""]);
  assert.ok(got.err.startsWith("hand: --n isn't JSON the flow can read: "), got.err);
});

test("the layer: a switch that is needed and not given is 2, and named", async () => {
  assert.match(await mistaken(["a"]), /\nhand: error: --label is needed\n$/);
  assert.match(await mistaken(["--on", "--n=1", "a"]), /\nhand: error: --label is needed\n$/);
});

test("the layer: --json and --input take the whole input, and nothing else with them", async () => {
  assert.equal(await made(["--json"], '{"z":1}'), '{"z":1}');
  for (const args of [["--json", "--label=x"], ["--json", "a"], ["--json", "--on"], ["--json", "--no-on"], ["--input=/dev/null", "--label=x"], ["--input", "/dev/null", "a"]]) {
    assert.match(await mistaken(args), /\nhand: error: --json and --input take the whole input as JSON: leave out the other arguments\n$/);
  }
});

test("the layer: with no field for text and no switch given, and for an input that is no record, standard input is the input", async () => {
  assert.equal(await made([], '{"z":1}', { content: null }), '{"z":1}');
  assert.equal(await made(["--"], '{"z":1}', { content: null }), '{"z":1}');
  assert.equal(await made(["--label=x"], "{", { content: null }), '{"label":"x","n":null,"on":null}');
  assert.equal(await made([], "[1.50]", { record: false, content: null, switches: [] }), "[1.5]");
  const none = await hand([], "", { content: null });
  assert.deepEqual([none.code, none.out, none.read], [3, "", true]);
});

test("the layer: text on standard input loses one final newline, and no more", async () => {
  for (const [stdin, text] of [["a", "a"], ["a\n", "a"], ["a\n\n", "a\n"], ["\n", ""], ["", ""], ["a\r\n", "a\r"], ["\na", "\na"], [" a \n", " a "]]) {
    assert.equal(await made(["--label=x"], stdin), $.writeJson(new Map([["label", "x"], ["n", null], ["on", null], ["text", text]])), JSON.stringify(stdin));
  }
});

test("the layer: a byte order mark is a character of the text, and no JSON starts with one", async () => {
  assert.equal(await made(["--label=x"], Uint8Array.of(0xef, 0xbb, 0xbf, 0x61)), '{"label":"x","n":null,"on":null,"text":"\ufeffa"}');
  const got = await hand(["--json"], Uint8Array.of(0xef, 0xbb, 0xbf, 0x7b, 0x7d));
  assert.deepEqual([got.code, got.out], [3, ""]);
  assert.ok(got.err.startsWith("hand: the input isn't JSON the flow can read: "), got.err);
});

test("the layer: several words are the text, joined by a space each, and standard input isn't read", async () => {
  const got = await hand(["--label=x", "a", "b  c", "", "d"], "{");
  assert.deepEqual([got.code, got.read, got.out], [0, false, '{"case":"Said","ended":"end","value":{"label":"x","n":null,"on":null,"text":"a b  c  d"}}\n']);
  const read = await hand(["--label=x"], "typed");
  assert.deepEqual([read.code, read.read], [0, true]);
});

test("the layer: after --, everything is text, the help's own switch too", async () => {
  assert.equal(await made(["--label=x", "--", "--help", "-h", "--on", "--no-such"], null), '{"label":"x","n":null,"on":null,"text":"--help -h --on --no-such"}');
});

test("the layer: --help and -h are the help where a switch may stand, and not where a value does", async () => {
  for (const args of [["--help"], ["-h"], ["a", "--help"], ["--label=x", "a", "-h"], ["--no-such", "--help"], ["--json", "--label=x", "-h"], ["--label=--help", "-h"]]) {
    const got = await hand(args, "{");
    assert.deepEqual([got.code, got.err, got.read], [0, "", false], JSON.stringify(args));
    assert.ok(got.out.startsWith("usage: hand [--help] [--json] [--input FILE] [--on | --no-on] [--label TEXT] [--n JSON] [TEXT ...]\n\nRuns the flow f.\n"), got.out);
  }
  for (const args of [["--label", "--help"], ["--label", "-h"], ["--input", "--help"], ["--json=1", "--help"], ["--help=1"], ["--on=1", "-h"]]) await mistaken(args);
  assert.equal(await made(["--label=-h", "a"], null), '{"label":"-h","n":null,"on":null,"text":"a"}');
});

test("the layer: a switch has its whole name and two dashes", async () => {
  for (const args of [["--label=x", "-n", "1", "a"], ["--label=x", "-n=1", "a"], ["--label=x", "-n1", "a"], ["--lab=x", "a"], ["--label=x", "--N=1", "a"]]) await mistaken(args);
  assert.match(await mistaken(["--label=x", "-n", "1", "a"]), /-n/);
});

test("the layer: a value that starts with - is a value when it is a number below zero or holds a space", async () => {
  for (const value of ["-5", "-.5", "-0.25", "-a b", "-\u0665", "-5\n", "-"]) {
    assert.equal(await made(["--label", value, "a"], null), $.writeJson(new Map([["label", value], ["n", null], ["on", null], ["text", "a"]])), JSON.stringify(value));
  }
  assert.equal(await made(["--label=x", "--n", "-5", "-7", "-a b"], null), '{"label":"x","n":-5,"on":null,"text":"-7 -a b"}');
  for (const value of ["-x", "-5x", "--5", "-1e5", "-5\n\n"]) await mistaken(["--label", value, "a"]);
});

test("the layer: what is wrong is said with the argument as it was given", async () => {
  const none = { content: null };
  for (const value of ["-5", "-a b", "-\u0665"]) {
    const err = await mistaken(["--label=x", value], none);
    assert.ok(err.includes(value), err);
  }
  assert.ok((await mistaken(["--label=x", "a", "--on", "-5", "-6"])).includes("-5"));
});

test("the layer: each way a run rests is its own exit code, and the rest is written", async () => {
  const input = '{"label":"x","n":null,"on":null,"text":"a"}';
  const rests = [
    [(given) => new $.Ended("f", "end", "Said", given), 0, `{"case":"Said","ended":"end","value":${input}}\n`],
    [(given) => new $.Ended("f", "end", "Failed", given), 1, `{"case":"Failed","ended":"end","value":${input}}\n`],
    [(given) => new $.HandedOff("f", "quiet", given), 0, ""],
    [(given) => new $.HandedOff("f", "loud", given), 4, `{"handedOff":"loud","input":${input}}\n`],
    [() => new $.Waiting("f", "open"), 4, '{"waiting":"open"}\n'],
    [(given) => new $.Unanswered("f", "open", given), 4, `{"input":${input},"unanswered":"open"}\n`],
  ];
  for (const [rest, code, out] of rests) {
    const got = await hand(["--label=x", "a"], null, { run: async (given) => rest(given) });
    assert.deepEqual([got.code, got.out, got.err], [code, out, ""]);
  }
});

test("the layer: an ending's plain field is written as text, and --json writes the rest whole", async () => {
  const plain = { plain: new Map([["Said", "text"]]) };
  const text = await hand(["--label=x", "a", "b"], null, plain);
  assert.deepEqual([text.code, text.out, text.err], [0, "a b\n", ""]);
  const whole = await hand(["--json"], '{"text":"a b"}', plain);
  assert.deepEqual([whole.code, whole.out], [0, '{"case":"Said","ended":"end","value":{"text":"a b"}}\n']);
  const other = await hand(["--label=x", "a"], null, { ...plain, run: async (given) => new $.Ended("f", "end", "Failed", given) });
  assert.deepEqual([other.code, other.out], [1, '{"case":"Failed","ended":"end","value":{"label":"x","n":null,"on":null,"text":"a"}}\n']);
});

test("the layer: what the library refuses is 3, a body nobody wrote is 5 and names its node, and a fault is a fault", async () => {
  const broken = await hand(["--label=x", "a"], null, { run: async () => { throw new $.ContractBroken("f", "judge", null, null); } });
  assert.deepEqual([broken.code, broken.out, broken.err], [3, "", "hand: f, node judge: the output isn't what the node promises for its input\n"]);
  const unwritten = await hand(["--label=x", "a"], null, { run: async () => { throw new $.NoBody("judge", "f"); } });
  assert.deepEqual([unwritten.code, unwritten.out, unwritten.err], [5, "", "hand: judge of f has no body yet\n"]);
  const types = { ...TYPES, inputs: new Map([["f/s", { read: () => { throw new $.Refused("expected something else"); } }]]) };
  const refused = await call((argv, io) => cli.command(HAND, argv, io, types), ["--label=x", "a"], null);
  assert.deepEqual([refused.code, refused.out, refused.err], [3, "", "hand: expected something else\n"]);
  await assert.rejects(hand(["--label=x", "a"], null, { run: async () => { throw new TypeError("a fault of the body's own"); } }), TypeError);
});

test("the layer: a reader that has gone is 141, for the result and for the help, and another fault of writing is a fault", async () => {
  const closed = (code) => ({ stdin: async () => new Uint8Array(0), stderr: async () => {}, stdout: async () => { throw Object.assign(new Error("write"), { code }); } });
  assert.equal(await cli.command(HAND, ["--label=x", "a"], closed("EPIPE"), TYPES), 141);
  assert.equal(await cli.command(HAND, ["--help"], closed("EPIPE"), TYPES), 141);
  await assert.rejects(cli.command(HAND, ["--label=x", "a"], closed("EIO"), TYPES), { code: "EIO" });
});

/**
 * A command, held to the cases Lean derived from its flow's run fixtures: the arguments and standard input it is
 * given, the exit code it gives, and what it writes. Then held where no case reaches: to what it can't take.
 */
function command(name, entry, spec) {
  const fixture = $.parseJson(readFileSync(new URL(`./fixtures/cli/${name}.json`, import.meta.url), "utf8"));
  const cases = fixture.get("cases");
  // What every language's command refuses, whatever its flow means. A command with no case has these too.
  const refusals = fixture.get("refusals");
  test(`command ${name}: what every command refuses, with its exit code, nothing written, and what is wrong said`, async () => {
    assert.ok(Array.isArray(refusals) && refusals.length > 0, "the fixture has no refusal");
    for (const held of refusals) {
      const got = await call(entry, held.get("args"), held.get("stdin"));
      assert.deepEqual([BigInt(got.code), got.out], [held.get("exit").whole(), ""], `${held.get("name")}: ${got.err}`);
      said(got.err);
    }
  });
  if (cases.length === 0) {
    // Lean derived no case: the flow needs a body or a provided interface, and its runs had answers the command
    // hasn't. So the command is held to the library itself, on each input of the flow's own runs.
    const runs = $.parseJson(readFileSync(new URL(`./fixtures/${spec.flow}/run.json`, import.meta.url), "utf8")).get("cases");
    test(`command ${name}: with no case of Lean's, each run's input rests as the library says, and an unwritten body is 5`, async () => {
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
        const got = await call(entry, ["--json"], $.writeJson(run.get("in")));
        if (unwritten !== null) {
          assert.ok(unwritten.message.includes(unwritten.node) && unwritten.node !== "");
          assert.deepEqual([got.code, got.out, got.err], [5, "", `${name}: ${unwritten.message}\n`]);
        } else {
          assert.ok([0, 1, 4].includes(got.code), `${got.code}: ${got.err}`);
          if (got.out !== "") assert.equal(got.out, `${$.writeJson($.restToJson(codec, rest))}\n`);
        }
      }
    });
  }
  for (const held of cases) {
    test(`command ${name}: ${held.get("name")}`, async () => {
      const got = await call(entry, held.get("args"), held.get("stdin"));
      assert.equal(BigInt(got.code), held.get("exit").whole(), got.err);
      if (got.code === 0) assert.equal(got.err, "");
      assert.equal(got.out, written(held));
    });
  }
  const launcher = join(ROOT, "bin", `${name}.js`);
  const started = (args, input) => spawnSync(process.execPath, [launcher, ...args], { input: input === null ? undefined : input });
  for (const held of cases.slice(0, 3)) {
    test(`command ${name}, as a process: ${held.get("name")}`, () => {
      const got = started(held.get("args"), held.get("stdin"));
      assert.equal(BigInt(got.status), held.get("exit").whole(), String(got.stderr));
      assert.equal(String(got.stdout), written(held));
    });
  }
  test(`command ${name}, as a process: --help`, () => {
    const got = started(["--help"], null);
    assert.equal(got.status, 0);
    assert.ok(String(got.stdout).startsWith(`usage: ${name} `), String(got.stdout));
    assert.equal(String(got.stderr), "");
  });
  test(`command ${name}, as a process whose reader has gone: 141, and nothing said`, async () => {
    const child = spawn(process.execPath, [launcher, "--help"], { stdio: ["ignore", "pipe", "pipe"] });
    child.stdout.destroy();
    const err = [];
    child.stderr.on("data", (part) => err.push(part));
    const [code] = await once(child, "exit");
    assert.deepEqual([code, String(Buffer.concat(err))], [141, ""]);
  });
  test(`command ${name}, as a process: a switch it doesn't have`, () => {
    const got = started(["--no-such-switch-as-this"], "");
    assert.equal(got.status, 2);
    assert.equal(String(got.stdout), "");
    said(String(got.stderr));
  });
  for (const flag of ["--help", "-h"]) {
    test(`command ${name}: ${flag}`, async () => {
      const got = await call(entry, [flag], null);
      assert.deepEqual([got.code, got.err, got.read], [0, "", false]);
      assert.ok(got.out.startsWith(`usage: ${name} `), got.out);
      for (const [, switchName] of spec.switches) assert.ok(got.out.includes(`--${switchName}`), `the help doesn't name --${switchName}`);
    });
  }
  const wrong = [
    ["a switch it doesn't have", ["--no-such-switch-as-this"]],
    ["a letter it doesn't have", ["-x"]],
    ["--json with a value", ["--json=1"]],
    ["--no-json", ["--no-json"]],
    ["--input with no file", ["--input"]],
    ["--input of a file that isn't there", ["--input", join(ROOT, "no", "such", "file.json")]],
    ["--json with --input of a file that isn't there", ["--json", "--input", join(ROOT, "no", "such", "file.json")]],
    ["--input of a folder", ["--input", ROOT]],
    ["--json with something after it", ["--json", "--", "more"]],
  ];
  for (const [what, args] of wrong) {
    test(`command ${name}, given ${what}: 2, and what is wrong`, async () => {
      const got = await call(entry, args, null);
      assert.deepEqual([got.code, got.out, got.read], [2, "", false]);
      said(got.err);
      assert.ok(got.err.startsWith(`usage: ${name} `), got.err);
    });
  }
  const refused = [
    ["standard input that isn't UTF-8", Uint8Array.of(0x7b, 0xff, 0x7d)],
    ["standard input that isn't JSON", "{"],
    ["standard input that is empty", ""],
    ["standard input that says one name twice", '{"a":1,"a":2}'],
    ["standard input that starts with a byte order mark", "\ufeff{}"],
    ["JSON that is 10,001 deep", "[".repeat(10001) + "]".repeat(10001)],
    ["a number with an exponent beyond any value's", "[1e2000000]"],
  ];
  for (const [what, stdin] of refused) {
    test(`command ${name}, given --json and ${what}: 3, and what is wrong`, async () => {
      const got = await call(entry, ["--json"], stdin);
      assert.deepEqual([got.code, got.out], [3, ""]);
      said(got.err);
      assert.ok(got.err.startsWith(`${name}: `), got.err);
    });
  }
  test(`command ${name}, given an argument that is no text: 3`, async () => {
    const got = await call(entry, ["--json", "--input=\ud800"], null);
    assert.deepEqual([got.code, got.out], [3, ""]);
    said(got.err);
  });
  const whole = cases.find((held) => held.get("name").endsWith("-json"));
  if (whole !== undefined) {
    test(`command ${name}, given --input: the file is the input, and standard input isn't read`, async (t) => {
      const folder = mkdtempSync(join(tmpdir(), "flow-cli-"));
      t.after(() => rmSync(folder, { recursive: true }));
      const file = join(folder, "input.json");
      writeFileSync(file, whole.get("stdin"));
      const asJson = await call(entry, ["--json", "--input", file], "{");
      assert.deepEqual([BigInt(asJson.code), asJson.out, asJson.read], [whole.get("exit").whole(), written(whole), false], asJson.err);
      const alone = await call(entry, [`--input=${file}`], "{");
      assert.deepEqual([BigInt(alone.code), alone.read], [whole.get("exit").whole(), false], alone.err);
      // Without --json the result is as the switches give it: the ending's plain field where it has one.
      const asSwitches = cases.find((held) => held.get("name") === whole.get("name").replace(/-json$/, "-switches"));
      if (asSwitches !== undefined) assert.equal(alone.out, written(asSwitches));
      const twice = await call(entry, ["--input", join(ROOT, "no", "such", "file.json"), "--input", file, "--json", "--json"], null);
      assert.deepEqual([BigInt(twice.code), twice.out], [whole.get("exit").whole(), written(whole)], "a switch given twice is its last");
    });
  }
  // A case that gives its input by switches, to change one switch of.
  const based = (switchName) => cases.find((held) => held.get("name").endsWith("-switches")
    && held.get("args").some((arg) => arg.startsWith(`--${switchName}=`)));
  for (const [, switchName, kind, required] of spec.switches) {
    const base = based(switchName);
    if (kind === "flag") {
      test(`command ${name}, given --${switchName} with a value: 2`, async () => {
        const got = await call(entry, [`--${switchName}=true`], "");
        assert.deepEqual([got.code, got.out], [2, ""]);
        said(got.err);
      });
      continue;
    }
    test(`command ${name}, given --${switchName} with no value: 2`, async () => {
      const got = await call(entry, [`--${switchName}`], "");
      assert.deepEqual([got.code, got.out], [2, ""]);
      said(got.err);
    });
    if (base === undefined) continue;
    const others = base.get("args").filter((arg) => !arg.startsWith(`--${switchName}=`));
    test(`command ${name}, given --${switchName} twice: the last is taken`, async () => {
      const got = await call(entry, [`--${switchName}=${kind === "json" ? "{" : "\ud83d\ude00 another"}`, ...base.get("args")], base.get("stdin"));
      assert.deepEqual([BigInt(got.code), got.out], [base.get("exit").whole(), written(base)], got.err);
    });
    test(`command ${name}, given --${switchName} and then a number below zero: the number is its value`, async () => {
      const apart = await call(entry, [...others, `--${switchName}`, "-5"], base.get("stdin"));
      const joinedUp = await call(entry, [...others, `--${switchName}=-5`], base.get("stdin"));
      assert.deepEqual([apart.code, apart.out], [joinedUp.code, joinedUp.out]);
      assert.notEqual(apart.code, 2, apart.err);
    });
    if (kind === "json") {
      test(`command ${name}, given --${switchName} that isn't JSON: 3, and the switch is named`, async () => {
        const got = await call(entry, [...others, `--${switchName}={`], base.get("stdin"));
        assert.deepEqual([got.code, got.out], [3, ""]);
        said(got.err);
        assert.ok(got.err.includes(`--${switchName}`), got.err);
      });
      test(`command ${name}, given --${switchName} that isn't of its type: 3`, async () => {
        const got = await call(entry, [...others, `--${switchName}={"no":"such","type":[1e400]}`], base.get("stdin"));
        assert.deepEqual([got.code, got.out], [3, ""]);
        said(got.err);
      });
    }
    if (required) {
      test(`command ${name}, without --${switchName}: 2, and the switch is named`, async () => {
        const got = await call(entry, others.length === 0 && !spec.content ? ["--"] : others, base.get("stdin"));
        assert.equal(got.out, "");
        said(got.err);
        // With no switch at all and no content field, the input is read as JSON from standard input.
        if (others.length === 0 && !spec.content) assert.equal(got.code, 3);
        else assert.ok(got.code === 2 && got.err.includes(`--${switchName} is needed`), got.err);
      });
    }
  }
  if (spec.content) {
    const words = cases.find((held) => held.get("name").endsWith("-words"));
    if (words !== undefined) {
      test(`command ${name}, given its text as words: standard input isn't read`, async () => {
        const got = await call(entry, words.get("args"), "{");
        assert.deepEqual([BigInt(got.code), got.out, got.read], [words.get("exit").whole(), written(words), false], got.err);
      });
      test(`command ${name}, given text after a later switch: 2`, async () => {
        const first = spec.switches.find(([, , kind]) => kind !== "flag");
        if (first === undefined) return;
        const got = await call(entry, ["one", `--${first[1]}=${first[2] === "json" ? "null" : "x"}`, "two"], null);
        assert.deepEqual([got.code, got.out], [2, ""]);
        said(got.err);
      });
      const before = words.get("args").slice(0, words.get("args").indexOf("--"));
      test(`command ${name}, given text that starts with -: a number below zero and text with a space are text`, async () => {
        for (const text of ["-5", "-.5", "-a b"]) {
          const bare = await call(entry, [...before, text, "more"], null);
          const after = await call(entry, [...before, "--", text, "more"], null);
          assert.deepEqual([bare.code, bare.out, bare.err], [after.code, after.out, after.err], text);
          assert.notEqual(bare.code, 2, bare.err);
        }
      });
      test(`command ${name}, given text that looks like what stands in for an argument: it is the text`, async () => {
        const plain = await call(entry, [...before, "--", "x", "y"], null);
        for (const odd of ["\u00000", "\u0000\u00000"]) {
          const got = await call(entry, [...before, "-5", "--", odd, "y"], null);
          const same = await call(entry, [...before, "--", "-5", odd, "y"], null);
          assert.deepEqual([got.code, got.out], [same.code, same.out]);
          assert.equal(got.code, plain.code);
          if (got.code === 0 && plain.out.includes("x")) assert.ok(got.out.includes(odd) && !got.out.replaceAll(odd, "").includes("-5 -5"), got.out);
        }
      });
      test(`command ${name}, given text that isn't UTF-8 on standard input: 3`, async () => {
        const args = before;
        const got = await call(entry, args, Uint8Array.of(0x61, 0xff));
        assert.deepEqual([got.code, got.out], [3, ""]);
        said(got.err);
      });
    }
  } else {
    test(`command ${name}, given text it has no field for: 2`, async () => {
      const got = await call(entry, ["--", "words"], "");
      assert.deepEqual([got.code, got.out, got.read], [2, "", false]);
      said(got.err);
    });
  }
}
