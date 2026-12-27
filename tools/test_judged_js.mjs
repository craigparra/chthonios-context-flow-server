// What a judge runs in a golden JavaScript package: the examples of the corpus check's check-claim, and the breaks
// of its body. tools/test_emitted_js.sh runs this in a container, with the package copied to JUDGED_PACKAGE and what
// it names installed there, and the body of examples/bodies/js at JUDGED_BODY.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

const { JUDGED_PACKAGE, JUDGED_BODY } = process.env;
const FILE = "src/bodies/check-item/check-claim.js";
const FIXTURE = "test/fixtures/examples/check-item/check-claim.json";
const written = readFileSync(JUDGED_BODY, "utf8");
const names = ["passed", "failed", "unsure", "empty-id", "not-a-claim", "no-number", "long-number", "leading-zero"].map((name) => `check-item/check-claim/${name}`);

/** A copy of the package, with `body` as the body of check-claim when one is given. */
function packageWith(t, body) {
  const top = mkdtempSync(join(tmpdir(), "judged-"));
  t.after(() => rmSync(top, { recursive: true, force: true }));
  const folder = join(top, "package");
  cpSync(JUDGED_PACKAGE, folder, { recursive: true, verbatimSymlinks: true });
  if (body !== undefined) writeFileSync(join(folder, FILE), body);
  return folder;
}

/** What a command of the package's manifest does in `folder`: its exit, what it printed, and its last line as JSON. */
function run(folder, name, env = {}) {
  const command = JSON.parse(readFileSync(join(folder, "flow-manifest.json"), "utf8")).tests[name];
  const done = spawnSync(command[0], command.slice(1), { cwd: folder, encoding: "utf8", env: { ...process.env, ...env } });
  let said = null;
  try {
    said = JSON.parse(done.stdout.trimEnd().split("\n").at(-1));
  } catch {
    // no result
  }
  // The notes are what a judge shows, and the same are told on standard error.
  for (const note of said?.notes ?? []) assert.ok(done.stderr.includes(note), note);
  if (said !== null) delete said.notes;
  return { status: done.status, stdout: done.stdout, stderr: done.stderr, said };
}

/** Every file under a folder with its digest, but for what is installed. */
function digests(folder, under = "") {
  const out = [];
  for (const name of readdirSync(join(folder, under)).sort()) {
    if (name === "node_modules") continue;
    const path = join(under, name);
    if (statSync(join(folder, path)).isDirectory()) out.push(...digests(folder, path));
    else out.push([path, createHash("sha256").update(readFileSync(join(folder, path))).digest("hex")]);
  }
  return out;
}

const broken = (from, to) => {
  assert.ok(written.includes(from), `the body has no ${from}`);
  return written.replace(from, to);
};

test("a body nobody has written fails each example, and the rest still run", (t) => {
  const done = run(packageWith(t), "examples");
  assert.equal(done.status, 1);
  assert.deepEqual(done.said, { passed: 0, of: 8, failed: names, contract: [] });
  assert.match(done.stderr, /check-item\/check-claim\/passed: NoBody: check-claim of check-item has no body yet/);
});

test("the body of examples/bodies/js passes every example", (t) => {
  const done = run(packageWith(t, written), "examples");
  assert.deepEqual([done.status, done.said, done.stderr], [0, { passed: 8, of: 8, failed: [], contract: [] }, ""]);
  assert.equal(done.stdout.trim().split("\n").length, 1);
});

test("a broken body fails the examples it breaks, and what a hidden example asks for is never printed", (t) => {
  const done = run(packageWith(t, broken('"not a claim: " + input.id', '"no claim: " + input.id').replace("rest === 1n", "rest === 4n")), "examples");
  assert.equal(done.status, 1);
  assert.deepEqual(done.said, { passed: 5, of: 8, failed: [names[0], names[4], names[7]], contract: [] });
  // A shown example says what it got and what it wanted. A hidden one is named, and no more.
  assert.match(done.stderr, /check-item\/check-claim\/passed: it gave \{"tag":"Judged","value":\{"verdict":\{"tag":"Unsure"\}\}\}, not \{"tag":"Judged","value":\{"verdict":\{"tag":"Passed"\}\}\}/);
  assert.match(done.stderr, /^check-item\/check-claim\/not-a-claim: failed$/m);
  assert.match(done.stderr, /^check-item\/check-claim\/leading-zero: failed$/m);
  assert.doesNotMatch(done.stdout + done.stderr, /unit-7|claim-04|not a claim/);
});

test("a body that throws, gives undefined, gives what is no case or never answers fails its example and no other", (t) => {
  const body = `import * as T from "../../types.js";
let call = 0;
export function checkClaim(input) {
  call += 1;
  if (call === 1) { setTimeout(() => { throw new Error("thrown late"); }, 0); return new Promise(() => {}); }
  if (call === 2) return undefined;
  if (call === 3) return new Promise(() => {});
  if (call === 4) throw new Error("no " + input.id);
  if (call === 5) throw "a text";
  if (call === 6) { setInterval(() => {}, 1000); return null; }
  if (call === 7) return Promise.reject(new Error("later"));
  return new T.Judged({ verdict: new T.Passed() });
}
`;
  const done = run(packageWith(t, body), "examples");
  assert.equal(done.status, 1);
  // The sixth leaves a timer running, and the run still ends. The last is written as the example asks, and is no JudgedValue.
  assert.deepEqual(done.said, { passed: 1, of: 8, failed: names.filter((name) => name !== names[5]), contract: [] });
  assert.match(done.stderr, /passed: Error: thrown late/);
  assert.match(done.stderr, /failed: it gave undefined/);
  assert.doesNotMatch(done.stderr, /a text|later$/m);
});

test("a body that can't be read fails each of its examples", (t) => {
  for (const body of ["export function checkClaim(input) { return ;", "export const other = 1;\n", "await new Promise(() => {});\nexport function checkClaim() { return null; }\n"]) {
    const done = run(packageWith(t, body), "examples");
    assert.equal(done.status, 1);
    assert.deepEqual(done.said, { passed: 0, of: 8, failed: names, contract: [] });
    assert.match(done.stderr, /check-item\/check-claim: the body can't be read: /);
    assert.match(done.stderr, /^check-item\/check-claim\/passed: the body can't be read$/m);
  }
});

test("each break of the body fails an example, in a copy, and the folder is as it was", (t) => {
  const folder = packageWith(t, written);
  const temporary = mkdtempSync(join(tmpdir(), "judged-tmp-"));
  t.after(() => rmSync(temporary, { recursive: true, force: true }));
  const before = digests(folder);
  const touched = statSync(join(folder, FILE)).mtimeMs;
  const done = run(folder, "mutation", { TMPDIR: temporary });
  assert.equal(done.status, 0, done.stderr);
  assert.deepEqual(done.said.survivors, []);
  assert.ok(done.said.breaks >= 20, `only ${done.said.breaks} breaks`);
  // Nothing in the folder was written, not even back as it was.
  assert.deepEqual(digests(folder), before);
  assert.equal(statSync(join(folder, FILE)).mtimeMs, touched);
  assert.deepEqual(readdirSync(temporary), []);
});

test("two weak examples leave survivors, each in the body's file", (t) => {
  const folder = packageWith(t, written);
  const fixture = JSON.parse(readFileSync(join(folder, FIXTURE), "utf8"));
  fixture.examples = fixture.examples.slice(0, 2);
  writeFileSync(join(folder, FIXTURE), JSON.stringify(fixture));
  assert.deepEqual(run(folder, "examples").said, { passed: 2, of: 2, failed: [], contract: [] });
  const done = run(folder, "mutation");
  assert.equal(done.status, 0, done.stderr);
  assert.ok(done.said.survivors.length >= 2 && done.said.survivors.length < done.said.breaks, JSON.stringify(done.said));
  const lines = written.split("\n");
  for (const survivor of done.said.survivors) {
    assert.deepEqual(Object.keys(survivor).sort(), ["change", "file", "line"]);
    assert.equal(survivor.file, FILE);
    assert.ok(Number.isInteger(survivor.line) && survivor.line >= 1 && survivor.line <= lines.length);
    assert.equal(typeof survivor.change, "string");
  }
  assert.equal(readFileSync(join(folder, FILE), "utf8"), written);
});

test("with a body the examples refuse there is nothing to break: the mutation command exits 2 and prints no result", (t) => {
  for (const body of [undefined, broken("rest === 1n", "rest === 4n")]) {
    const done = run(packageWith(t, body), "mutation");
    assert.deepEqual([done.status, done.stdout], [2, ""]);
  }
});

test("a break changes one thing inside the body, and never what a module is imported from", async (t) => {
  const { breaks } = await import(join(packageWith(t), "scripts/mutation.js"));
  const source = `import * as T from "../../types.js";
export const limit = 3;
export function f(input) {
  // a comment with === and "text"
  if (input.id === "" || input.n >= limit) return { "kind": true, [\`\${input.id}\`]: 2n };
  return input.ok ? input.n * 2 : null;
}
export const g = (x) => x - 1;
`;
  const found = breaks(source);
  assert.deepEqual(found.map((one) => [one.line, one.change]), [
    [2, "3 to 4"],
    [5, "the condition to its opposite"], [5, "|| to &&"], [5, "=== to !=="], [5, '"" to "x"'], [5, ">= to <"], [5, "the return to null"],
    [5, "true to false"], [5, "2n to 3n"],
    [6, "the return to null"], [6, "the condition to its opposite"], [6, "* to +"], [6, "2 to 3"],
    [8, "the return to null"], [8, "- to +"], [8, "1 to 2"],
  ]);
  for (const one of found) {
    assert.notEqual(one.text, source);
    assert.ok(one.text.startsWith('import * as T from "../../types.js";\n'));
    assert.ok(one.text.includes('// a comment with === and "text"'));
    assert.doesNotMatch(one.change, /kind|types/);
  }
  assert.equal(found[4].text.split("\n")[4], '  if (input.id === "x" || input.n >= limit) return { "kind": true, [`${input.id}`]: 2n };');
  assert.equal(found[1].text.split("\n")[4], '  if (!(input.id === "" || input.n >= limit)) return { "kind": true, [`${input.id}`]: 2n };');
});
