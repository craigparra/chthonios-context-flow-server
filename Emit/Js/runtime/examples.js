// Runs each judged body on its examples: for this input, exactly this output.
//
// Then, when every example passes, it runs each body on the inputs of its node's own fixtures, and holds what it gives
// to the node's types and its ensures. A body that isn't written for one of them fails here, where the generated tests
// skip it.
//
// The last line it prints is {"passed", "of", "failed", "contract", "notes"}, for a judge: `failed` names the
// examples, and `contract` the fixtures' inputs. It exits 0 when neither names any. An example no body may satisfy is
// {"error"}, and exits 2. What a hidden example asks for is never printed. Given `examples`, it runs the examples
// alone. With FLOW_JUDGE_ONLY, a judged node as <flow>/<node>, everything here is of that node alone. It is outside the folder `node --test` looks in, so a body nobody has
// written fails here and not in the generated tests.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import * as codec from "../src/codec.js";
import * as $ from "../src/runtime.js";

// A judged node: its flow, its name, its body's module and the function in it, and its flow's module.
const BODIES = [
__BODIES__
];
const ONLY = process.env.FLOW_JUDGE_ONLY;
const JUDGED = ONLY ? BODIES.filter(([flow, node]) => `${flow}/${node}` === ONLY) : BODIES;

/** A fixture, read as Lean wrote it: no number passes through a JavaScript number. */
function fixture(...path) {
  return $.parseJson(readFileSync(join(fileURLToPath(new URL("..", import.meta.url)), "test", "fixtures", ...path), "utf8"));
}
const examplesOf = (flow, node) => fixture("examples", flow, `${node}.json`).get("examples");

/** Whether an output keeps what the node ensures. An interface with no answer here can't say no. */
function keeps(flow, node, input, output) {
  try {
    return flow.nodes.get(node).ensures(input, output, flow.standard());
  } catch (fault) {
    if (fault instanceof $.NoAnswer) return true;
    throw fault;
  }
}

/** Prints the last line and ends the process: a body may leave a timer running. It may also have printed a line it
 * didn't end. */
function end(result, code) {
  process.stdout.write(`\n${JSON.stringify(result)}\n`, () => process.exit(code));
  return new Promise(() => {});
}

const say = (fault) => (fault instanceof Error ? `${fault.name}: ${fault.message}` : `it threw ${String(fault)}`);

// Each example in turn: its name, whether its values may be printed, and why it failed, or null.
const results = [];
// What ends the wait for the body that is running, when it will never answer.
let waiting = null;

/** What a body's promise gives. One that never settles, with nothing left that could settle it, is a failure and
 * not the end of the examples. */
function answered(promise) {
  return new Promise((resolve, reject) => {
    waiting = reject;
    promise.then(resolve, reject);
  }).finally(() => {
    waiting = null;
  });
}

process.on("beforeExit", () => {
  if (waiting === null) return;
  const give = waiting;
  waiting = null;
  setImmediate(() => give(new Error("the body never answered")));
});

/** What a body throws outside its answer: it fails the example that is running, or the one that just ran. */
function stray(fault) {
  if (waiting !== null) {
    const give = waiting;
    waiting = null;
    give(fault);
  } else if (results.length > 0 && results[results.length - 1].why === null) results[results.length - 1].why = say(fault);
}
process.on("uncaughtException", stray);
process.on("unhandledRejection", stray);

/** Why the body fails one example, or null. The output is compared as the codec writes it. */
async function tried(body, ins, outs, example) {
  try {
    const want = $.writeJson(example.get("out"));
    const output = await answered((async () => body(ins.read(example.get("in"))))());
    if (output === undefined) return "it gave undefined: give one of the node's cases, or null for no answer";
    if (output !== null && !outs.is(output)) return "what it gave isn't one of the node's cases";
    const got = $.writeJson(output === null ? null : outs.write(output));
    return got === want ? null : `it gave ${got}, not ${want}`;
  } catch (fault) {
    return say(fault);
  }
}

if (JUDGED.length === 0) await end({ error: `${ONLY} is no node of this package that has examples` }, 2);
const whole = process.argv[2] !== "examples";
for (const [flow, node, , , of] of whole ? JUDGED : []) {
  let held;
  try {
    held = (await answered(import(of))).flow;
  } catch {
    continue; // a body that can't be read, which its examples say below
  }
  const [ins, outs] = [codec.inputs.get(`${flow}/${node}`), codec.outputs.get(`${flow}/${node}`)];
  for (const example of examplesOf(flow, node)) {
    if (example.get("out") === null || keeps(held, node, ins.read(example.get("in")), outs.read(example.get("out")))) continue;
    await end({ error: `the example ${flow}/${node}/${example.get("name")} asks for an output that breaks what ${node} ensures, so no body may give it` }, 2);
  }
}

for (const [flow, node, module, name] of JUDGED) {
  const key = `${flow}/${node}`;
  let body = null;
  let unread = null;
  try {
    body = (await answered(import(module)))[name];
    if (typeof body !== "function") unread = `it exports no function ${name}`;
  } catch (fault) {
    unread = say(fault);
  }
  // A body that can't be read fails each of its examples.
  if (unread !== null) console.error(`${key}: the body can't be read: ${unread}`);
  for (const example of examplesOf(flow, node)) {
    const result = { name: `${key}/${example.get("name")}`, shown: example.get("shown") === true, why: null };
    results.push(result);
    const why = unread !== null ? "the body can't be read" : await tried(body, codec.inputs.get(key), codec.outputs.get(key), example);
    if (result.why === null) result.why = why;
  }
}

const failed = results.filter((result) => result.why !== null);
const notes = failed.map((result) => (result.shown ? `${result.name}: ${result.why}` : `${result.name}: failed`));
const passed = results.length - failed.length;

/** Why the body doesn't keep its node's types and ensures on an input of the node's own fixtures, or null. */
async function broke(body, flow, node, ins, outs, given) {
  try {
    const output = await answered((async () => body(ins.read(given)))());
    if (output === undefined) return "it gave undefined: give one of the node's cases, or null for no answer";
    if (output === null) return null;
    if (!outs.is(output)) return "what it gave isn't one of the node's cases";
    const written = $.writeJson(outs.write(output));
    if ($.writeJson(outs.write(outs.read(outs.write(output)))) !== written) return "what it gave doesn't read back from its JSON";
    return keeps(flow, node, ins.read(given), output) ? null : `it gave ${written}, which breaks what ${node} ensures`;
  } catch (fault) {
    return say(fault);
  }
}

const contract = [];
if (whole && failed.length === 0) {
  for (const [flow, node, module, name, of] of JUDGED) {
    const key = `${flow}/${node}`;
    const body = (await import(module))[name];
    const held = (await import(of)).flow;
    for (const one of fixture(flow, "nodes", `${node}.json`).get("cases")) {
      const result = { name: `${key}/${one.get("name")}`, why: null };
      results.push(result);
      const why = await broke(body, held, node, codec.inputs.get(key), codec.outputs.get(key), one.get("in"));
      if (result.why === null) result.why = why;
      contract.push(result);
    }
  }
}
const unkept = contract.filter((result) => result.why !== null);
for (const result of unkept) notes.push(`${result.name}, an input of the generated tests: ${result.why}`);
for (const note of notes) console.error(note);
await end({ passed, of: passed + failed.length, failed: failed.map((result) => result.name), contract: unkept.map((result) => result.name), notes },
  failed.length + unkept.length === 0 ? 0 : 1);
