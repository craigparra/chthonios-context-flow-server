// How a run rests.

/** @typedef {Ended | HandedOff | NoEdge | Waiting | Unanswered | UnansweredCall} Rest How a run rests. */

/** A node gave a case that ends the run. */
export class Ended {
  constructor(flow, node, caseName, value) {
    this.flow = flow;
    this.node = node;
    this.case = caseName;
    this.value = value;
    Object.freeze(this);
  }
}

/** The run reached a handoff node. */
export class HandedOff {
  constructor(flow, node, input) {
    this.flow = flow;
    this.node = node;
    this.input = input;
    Object.freeze(this);
  }
}

/** No edge, or more than one, accepts the node's output. `matching` names the edges whose guards hold. */
export class NoEdge {
  constructor(flow, node, output, matching) {
    this.flow = flow;
    this.node = node;
    this.output = output;
    this.matching = matching;
    Object.freeze(this);
  }
}

/** A gathering node answered Wait: some run it gathers hasn't finished. */
export class Waiting {
  constructor(flow, node) {
    this.flow = flow;
    this.node = node;
    Object.freeze(this);
  }
}

/** An effect or relation node gave no answer. */
export class Unanswered {
  constructor(flow, node, input) {
    this.flow = flow;
    this.node = node;
    this.input = input;
    Object.freeze(this);
  }
}

/** A provided interface had no answer for a call the node needed. */
export class UnansweredCall {
  constructor(flow, node, interfaceName, args) {
    this.flow = flow;
    this.node = node;
    this.interface = interfaceName;
    this.arguments = args;
    Object.freeze(this);
  }
}

/** What the caller supplied for a node isn't one of the node's cases, or breaks the node's ensures. The run stops:
 * nothing proved of the flow covers what would follow. */
export class ContractBroken extends Error {
  constructor(flow, node, input, output) {
    super(`${flow}, node ${node}: the output isn't what the node promises for its input`);
    this.name = "ContractBroken";
    this.flow = flow;
    this.node = node;
    this.input = input;
    this.output = output;
  }
}

/** A provided interface has no answer for these arguments. */
export class NoAnswer extends Error {
  constructor(interfaceName, args) {
    super(`${interfaceName} has no answer for these arguments`);
    this.name = "NoAnswer";
    this.interface = interfaceName;
    this.arguments = args;
  }
}

/** An effect or relation node whose body nobody has written yet. The body file that `flow emit` makes throws it, so
 * that a body not written is never taken for a body that has no answer. */
export class NoBody extends Error {
  constructor(node, flow) {
    super(`${node} of ${flow} has no body yet`);
    this.name = "NoBody";
    this.node = node;
    this.flow = flow;
  }
}

/** What isn't a value of the type it was read as, or isn't JSON. */
export class Refused extends Error {
  constructor(message) {
    super(message);
    this.name = "Refused";
  }
}

/** A value that is there, where the value may itself be null: the some of an optional of an optional. */
export class Some {
  constructor(value) {
    this.value = value;
    Object.freeze(this);
  }
}

// Text, counted and ordered by code point.

function unitKey(unit) {
  // A code unit's place in the order of code points: the halves of a pair come after every other unit.
  return unit < 0xd800 ? unit : unit >= 0xe000 ? unit - 0x800 : unit + 0x2000;
}

/** Two texts in the order of their code points: below zero, zero, or above. */
export function compareText(a, b) {
  const shared = Math.min(a.length, b.length);
  for (let at = 0; at < shared; at += 1) {
    const x = a.charCodeAt(at);
    const y = b.charCodeAt(at);
    if (x !== y) return unitKey(x) < unitKey(y) ? -1 : 1;
  }
  return a.length < b.length ? -1 : a.length > b.length ? 1 : 0;
}

/** Whether two values of the flow language are the same value, all the way down. A float equals itself bit for bit:
 * NaN is NaN, and -0 isn't 0. */
export function equal(a, b) {
  if (typeof a === "number") return typeof b === "number" && Object.is(a, b);
  if (a === b) return true;
  if (a === null || b === null || typeof a !== "object" || typeof b !== "object") return false;
  if (Object.getPrototypeOf(a) !== Object.getPrototypeOf(b)) return false;
  if (a instanceof Uint8Array) return a.length === b.length && a.every((byte, at) => byte === b[at]);
  if (Array.isArray(a)) return a.length === b.length && a.every((item, at) => equal(item, b[at]));
  if (a instanceof Set) return a.size === b.size && equal([...a], [...b]);
  if (a instanceof Map) return a.size === b.size && equal([...a], [...b]);
  const names = Object.keys(a);
  return names.length === Object.keys(b).length && names.every((name) => equal(a[name], b[name]));
}

const KINDS = new WeakMap();
let kinds = 0;

/** A number for each class, so that two values of two classes never have one key. */
function kindOf(value) {
  const kind = Object.getPrototypeOf(value);
  let found = KINDS.get(kind);
  if (found === undefined) {
    kinds += 1;
    found = kinds;
    KINDS.set(kind, found);
  }
  return found;
}

/** A text that two values share exactly when `equal` says they are the same value: what a list is searched by,
 * so that finding each of its elements among the rest isn't the square of its length. */
export function keyOf(value) {
  if (value === null) return "z";
  if (typeof value === "string") return `s${value.length}:${value}`;
  if (typeof value === "bigint") return `i${value};`;
  if (typeof value === "boolean") return value ? "t" : "f";
  if (typeof value === "number") return Object.is(value, -0) ? "n-0;" : `n${value};`;
  if (value instanceof Uint8Array) return `b${value.length}:${value.join(",")};`;
  if (Array.isArray(value)) return `[${value.length}:${value.map(keyOf).join("")}]`;
  if (value instanceof Set) return `{${value.size}:${[...value].map(keyOf).join("")}}`;
  if (value instanceof Map) return `<${value.size}:${[...value].map(([key, held]) => keyOf(key) + keyOf(held)).join("")}>`;
  return `(${kindOf(value)}:${Object.keys(value).map((name) => `${name.length}:${name}=${keyOf(value[name])}`).join("")})`;
}

/** Two values of a type that has an order: below zero, zero, or above. Whole numbers are in the order of numbers,
 * text of code points, a decimal of its number, and a float in the total order of IEEE 754. */
export function compare(a, b) {
  if (typeof a === "bigint") return a < b ? -1 : a > b ? 1 : 0;
  if (typeof a === "string") return compareText(a, b);
  if (typeof a === "number") {
    if (Object.is(a, b)) return 0;
    if (Number.isNaN(a)) return 1;
    if (Number.isNaN(b)) return -1;
    if (a === b) return Object.is(a, -0) ? -1 : 1;
    return a < b ? -1 : 1;
  }
  // A value with no order of its own is left where it is.
  return a !== null && typeof a === "object" && typeof a.compare === "function" ? a.compare(b) : 0;
}

export function lt(a, b) {
  return compare(a, b) < 0;
}

export function le(a, b) {
  return compare(a, b) <= 0;
}

/** Both sides, whatever the first is: a call of a provided interface on the right is made as the flow makes it. */
export function and(a, b) {
  return a && b;
}

export function or(a, b) {
  return a || b;
}

/** Whether every answer is true, each having been asked for. */
export function allOf(items, test) {
  return items.map(test).every((held) => held);
}

export function anyOf(items, test) {
  return items.map(test).some((held) => held);
}

/** The items in the order of their keys. Items with one key keep their order. */
export function sortBy(items, key) {
  const keyed = items.map((item) => [key(item), item]);
  keyed.sort((x, y) => compare(x[0], y[0]));
  return keyed.map((pair) => pair[1]);
}

/** Where the code can't come: a match with no arm for the case, which the checker never lets through. */
export function unreachable() {
  throw new TypeError("a value is of no case its type has");
}
