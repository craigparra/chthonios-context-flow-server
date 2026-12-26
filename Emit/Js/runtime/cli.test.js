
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
}

/**
 * A command, held to the cases Lean derived from its flow's run fixtures: the arguments and standard input it is
 * given, the exit code it gives, and what it writes. Then held where no case reaches: to what it can't take.
 */
function command(name, entry, spec) {
  const cases = $.parseJson(readFileSync(new URL(`./fixtures/cli/${name}.json`, import.meta.url), "utf8")).get("cases");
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
