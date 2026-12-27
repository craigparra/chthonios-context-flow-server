// Breaks each judged body in small ways, one at a time, and runs the examples on each.
//
// A break that every example still passes is a survivor: the examples don't tell that body from the right one. It
// works in a copy of the package and writes nothing here. The last line it prints is {"breaks", "survivors"}, for a
// judge. acorn reads the body, and is the one thing installed to do it: a body never needs it.
import { spawnSync } from "node:child_process";
import { cpSync, existsSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { parse } from "acorn";

const ROOT = fileURLToPath(new URL("..", import.meta.url));
// The body files of the nodes that have examples. Nothing else is broken.
const BODIES = [
__BODIES__
];
// With FLOW_JUDGE_ONLY, a judged node as <flow>/<node>, its body alone.
const ONLY = process.env.FLOW_JUDGE_ONLY;
const JUDGED = ONLY ? BODIES.filter(([key]) => key === ONLY) : BODIES;
const SECONDS = 30;

const COMPARE = { "===": "!==", "!==": "===", "==": "!=", "!=": "==", "<": ">=", ">=": "<", ">": "<=", "<=": ">" };
const ARITHMETIC = { "+": "-", "-": "+", "*": "+", "/": "*", "%": "/" };
const LOGICAL = { "&&": "||", "||": "&&" };

const isNode = (value) => typeof value === "object" && value !== null && typeof value.type === "string";

/** Every node of the tree with the node that holds it, in the order of the source. */
function nodesOf(tree) {
  const found = [];
  const walk = (node, parent) => {
    found.push([node, parent]);
    for (const [key, held] of Object.entries(node)) {
      if (key === "loc" || key === "range") continue;
      for (const child of Array.isArray(held) ? held : [held]) if (isNode(child)) walk(child, node);
    }
  };
  walk(tree, null);
  return found;
}

/** Whether a literal is a name and no value: what a module is imported from, or a member's own name. */
function isName(node, parent) {
  if (parent === null) return false;
  if (["ImportDeclaration", "ExportNamedDeclaration", "ExportAllDeclaration", "ImportExpression", "ImportAttribute"].includes(parent.type)) return true;
  if (["ImportSpecifier", "ExportSpecifier"].includes(parent.type)) return true;
  if (["Property", "MethodDefinition", "PropertyDefinition"].includes(parent.type)) return parent.key === node && !parent.computed;
  return parent.type === "ExpressionStatement" && typeof parent.directive === "string";
}

/** Each break of a body's source: the line, what was changed, and the broken source. They are in order of line. */
export function breaks(source) {
  const tokens = [];
  const tree = parse(source, { ecmaVersion: "latest", sourceType: "module", locations: true, onToken: tokens });
  const out = [];
  const put = (line, change, start, end, text) => {
    out.push({ line, change, text: source.slice(0, start) + text + source.slice(end) });
  };
  // The sign of an operation is the first token of its text between its two sides.
  const sign = (node) => tokens.find((token) => token.start >= node.left.end && token.end <= node.right.start
    && source.slice(token.start, token.end) === node.operator);
  const swap = (node, table) => {
    const at = Object.hasOwn(table, node.operator) ? sign(node) : undefined;
    if (at !== undefined) put(at.loc.start.line, `${node.operator} to ${table[node.operator]}`, at.start, at.end, table[node.operator]);
  };
  const emptied = (node) => node.type === "Literal" && node.value === null && node.regex === undefined && node.bigint === undefined;
  for (const [node, parent] of nodesOf(tree)) {
    const line = node.loc.start.line;
    if (node.type === "BinaryExpression") {
      swap(node, COMPARE);
      swap(node, ARITHMETIC);
    }
    if (node.type === "LogicalExpression") swap(node, LOGICAL);
    if (node.type === "Literal" && !isName(node, parent) && node.regex === undefined) {
      if (typeof node.value === "boolean") put(line, `${node.value} to ${!node.value}`, node.start, node.end, String(!node.value));
      else if (node.bigint !== undefined) put(line, `${node.raw} to ${BigInt(node.bigint) + 1n}n`, node.start, node.end, `${BigInt(node.bigint) + 1n}n`);
      else if (typeof node.value === "number") put(line, `${node.raw} to ${node.value + 1}`, node.start, node.end, String(node.value + 1));
      else if (typeof node.value === "string") {
        const to = node.value === "" ? '"x"' : '""';
        put(line, `${node.raw} to ${to}`.slice(0, 80), node.start, node.end, to);
      }
    }
    if (["IfStatement", "WhileStatement", "DoWhileStatement", "ConditionalExpression"].includes(node.type)
        || (node.type === "ForStatement" && node.test !== null)) {
      put(node.test.loc.start.line, "the condition to its opposite", node.test.start, node.test.end, `!(${source.slice(node.test.start, node.test.end)})`);
    }
    if (node.type === "ReturnStatement" && node.argument !== null && !emptied(node.argument)) {
      put(line, "the return to null", node.argument.start, node.argument.end, "null");
    }
    if (node.type === "ArrowFunctionExpression" && node.expression && !emptied(node.body)) {
      put(node.body.loc.start.line, "the return to null", node.body.start, node.body.end, "null");
    }
  }
  return out.map((found, at) => [found, at]).sort((a, b) => a[0].line - b[0].line || a[1] - b[1]).map(([found]) => found);
}

/** What the examples give in `folder`, or null when they don't finish or print no result. */
function examples(folder) {
  const done = spawnSync(process.execPath, ["scripts/examples.js", "examples"], { cwd: folder, encoding: "utf8", timeout: SECONDS * 1000,
    killSignal: "SIGKILL", stdio: ["ignore", "pipe", "ignore"], maxBuffer: 64 * 1024 * 1024 });
  if (done.error !== undefined || typeof done.stdout !== "string") return null;
  try {
    const said = JSON.parse(done.stdout.trimEnd().split("\n").at(-1));
    return typeof said === "object" && said !== null && Array.isArray(said.failed) && Number.isInteger(said.of) ? said : null;
  } catch {
    return null;
  }
}

/** The breaks tried and those that survived, or null when the examples don't all pass on the body as it is. */
function run() {
  const work = mkdtempSync(join(tmpdir(), "flow-mutation-"));
  try {
    const folder = join(work, "package");
    cpSync(ROOT, folder, { recursive: true, filter: (from) => !/(^|[\\/])(node_modules|\.git)$/.test(from) });
    // What is installed is used where it is, and never written to.
    if (existsSync(join(ROOT, "node_modules"))) symlinkSync(join(ROOT, "node_modules"), join(folder, "node_modules"), "dir");
    const whole = examples(folder);
    if (whole === null || whole.failed.length > 0 || whole.of === 0) return null;
    let count = 0;
    const survivors = [];
    for (const [, path] of JUDGED) {
      const source = readFileSync(join(folder, path), "utf8");
      for (const found of breaks(source)) {
        count += 1;
        writeFileSync(join(folder, path), found.text);
        const said = examples(folder);
        if (said !== null && said.failed.length === 0 && said.of === whole.of) survivors.push({ file: path, line: found.line, change: found.change });
      }
      writeFileSync(join(folder, path), source);
    }
    return { breaks: count, survivors };
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  if (JUDGED.length === 0) {
    console.log(JSON.stringify({ error: `${ONLY} is no node of this package that has examples` }));
    process.exit(2);
  }
  const result = run();
  if (result === null) {
    console.error("the examples don't all pass as the body is, so there is nothing to break");
    process.exit(2);
  }
  console.log(JSON.stringify(result));
}
