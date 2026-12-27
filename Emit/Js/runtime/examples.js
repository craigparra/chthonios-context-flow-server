// Runs each judged body on its examples: for this input, exactly this output.
//
// The last line it prints is {"passed", "of", "failed"}, for a judge. It exits 0 when every example passes. What a
// hidden example asks for is never printed. It is outside the folder `node --test` looks in, so a body nobody has
// written fails here and not in the generated tests.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import * as codec from "../src/codec.js";
import * as $ from "../src/runtime.js";

// A judged node: its flow, its name, its body's module and the function in it.
const BODIES = [
__BODIES__
];

/** A node's examples, read as Lean wrote them: no number passes through a JavaScript number. */
function examplesOf(flow, node) {
  const path = join(fileURLToPath(new URL("..", import.meta.url)), "test", "fixtures", "examples", flow, `${node}.json`);
  return $.parseJson(readFileSync(path, "utf8")).get("examples");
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

for (const [flow, node, module, name] of BODIES) {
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
for (const result of failed) console.error(result.shown ? `${result.name}: ${result.why}` : `${result.name}: failed`);
const line = JSON.stringify({ passed: results.length - failed.length, of: results.length, failed: failed.map((result) => result.name) });
// A body may leave a timer running, so the process is ended here, once the line is written.
process.stdout.write(`${line}\n`, () => process.exit(failed.length === 0 ? 0 : 1));
