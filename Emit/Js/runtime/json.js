
// JSON as Lean reads and writes it. A number keeps its own text: nothing passes through a JavaScript number.

/**
 * A JSON number: `mantissa / 10 ** exponent`, each a bigint. A number read from text is kept as it was written: its
 * digits, and how far its point is moved. So the exponent is below zero for a number written with a greater one
 * than it has places, as `1e9999` is one with the exponent -9999, and ten to that power is made only when something
 * asks for the number: a number nothing reads costs its length.
 */
export class Num {
  constructor(mantissa, exponent) {
    this.mantissa = mantissa;
    this.exponent = BigInt(exponent);
    Object.freeze(this);
  }

  /** The whole number this is, however it is written, or null when it has a fraction. */
  whole() {
    if (this.mantissa === 0n) return 0n;
    if (this.exponent === 0n) return this.mantissa;
    if (this.exponent < 0n) return this.mantissa * 10n ** -this.exponent;
    // A number with more places than its mantissa has bits has a fraction: ten to that many is the greater.
    if (this.exponent > BigInt(this.mantissa.toString(16).length) * 4n) return null;
    const unit = 10n ** this.exponent;
    return this.mantissa % unit === 0n ? this.mantissa / unit : null;
  }
}

/** The deepest an array or an object may be inside others and still be read, the outermost being 1. It is Lean's. */
export const JSON_DEPTH = 10000;

/** The greatest exponent a number may be written with, above zero. It is Lean's. One below zero has no limit. */
const JSON_EXPONENT = 100000n;

const JSON_NUMBER = /-?(?:0|[1-9][0-9]*)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]+))?/y;

/** The number a text writes as JSON writes one, or null: for what isn't one, and for an exponent above 100000. */
export function numberOf(text) {
  JSON_NUMBER.lastIndex = 0;
  const found = JSON_NUMBER.exec(text);
  if (found === null || found[0].length !== text.length) return null;
  return numberFound(found);
}

/** The number a match of JSON_NUMBER writes, or null when its exponent is one Lean refuses. */
function numberFound(found) {
  const fraction = found[1] ?? "";
  const written = found[2];
  let shift = 0n;
  if (written !== undefined) {
    const down = written[0] === "-";
    let at = down || written[0] === "+" ? 1 : 0;
    while (at < written.length - 1 && written[at] === "0") at += 1;
    // Seven digits are above the limit whatever they are, so nothing longer is ever made a number of.
    if (!down && written.length - at > 6) return null;
    shift = BigInt(written.slice(at));
    if (!down && shift > JSON_EXPONENT) return null;
    if (down) shift = -shift;
  }
  const whole = found[0].slice(0, found[0].length - (written === undefined ? 0 : written.length + 1)).replace(".", "");
  const mantissa = BigInt(whole);
  const exponent = BigInt(fraction.length) - shift;
  return new Num(mantissa, exponent);
}

/** JSON from text, as Lean reads it: null, true or false, a string, a Num, an array, or a Map for an object. An
 * object with a name twice isn't read, nor is an array or an object more than 10000 deep, nor a number written
 * with an exponent above 100000. Half of a surrogate pair that came without its other half is U+FFFD. What is open
 * is kept in a list, not in calls, so that depth never ends in a RangeError. */
export function parseJson(text) {
  let at = 0;
  const fail = (what) => {
    throw new Refused(`not JSON: ${what} at ${at}`);
  };
  const space = () => {
    for (;;) {
      const c = text[at];
      if (c !== " " && c !== "\t" && c !== "\n" && c !== "\r") return;
      at += 1;
    }
  };
  const string = () => {
    at += 1;
    let out = "";
    for (;;) {
      if (at >= text.length) fail("a string with no end");
      const c = text[at];
      if (c === '"') {
        at += 1;
        return out.toWellFormed();
      }
      if (c < " ") fail("a control character in a string");
      if (c !== "\\") {
        out += c;
        at += 1;
        continue;
      }
      const e = text[at + 1];
      at += 2;
      if (e === "u") {
        const hex = text.slice(at, at + 4);
        if (!/^[0-9a-fA-F]{4}$/.test(hex)) fail("a \\u without four hex digits");
        out += String.fromCharCode(parseInt(hex, 16));
        at += 4;
      } else if (e === '"' || e === "\\" || e === "/") out += e;
      else if (e === "b") out += "\b";
      else if (e === "f") out += "\f";
      else if (e === "n") out += "\n";
      else if (e === "r") out += "\r";
      else if (e === "t") out += "\t";
      else fail("an escape JSON doesn't have");
    }
  };
  const name = () => {
    space();
    if (text[at] !== '"') fail("a name that isn't a string");
    const found = string();
    space();
    if (text[at] !== ":") fail("a name with no colon");
    at += 1;
    return found;
  };
  if (typeof text !== "string") throw new Refused("not JSON: no text");
  // Each array or object that is open: what it holds so far, and for an object the name whose value is being read.
  const open = [];
  for (;;) {
    // A value starts here. One that is whole at once is `held`. An array or an object with something in it is opened.
    space();
    const c = text[at];
    let held;
    if (c === "[" || c === "{") {
      if (open.length >= JSON_DEPTH) fail(`an array or an object more than ${JSON_DEPTH} deep`);
      at += 1;
      space();
      if (text[at] === (c === "[" ? "]" : "}")) {
        at += 1;
        held = c === "[" ? [] : new Map();
      } else {
        open.push(c === "[" ? { items: [] } : { found: new Map(), name: name() });
        continue;
      }
    } else if (c === '"') held = string();
    else if (text.startsWith("null", at)) [held, at] = [null, at + 4];
    else if (text.startsWith("true", at)) [held, at] = [true, at + 4];
    else if (text.startsWith("false", at)) [held, at] = [false, at + 5];
    else {
      JSON_NUMBER.lastIndex = at;
      const found = JSON_NUMBER.exec(text);
      if (found === null) fail("no value");
      held = numberFound(found);
      if (held === null) fail("a number written with an exponent above 100000");
      at += found[0].length;
    }
    // A value is whole. It goes into what is open, and whatever that closes is whole in its turn.
    for (;;) {
      if (open.length === 0) {
        space();
        if (at !== text.length) fail("more after the value");
        return held;
      }
      const top = open[open.length - 1];
      if (top.items !== undefined) {
        top.items.push(held);
        space();
        if (text[at] === ",") {
          at += 1;
          break;
        }
        if (text[at] !== "]") fail("an array with no end");
        held = top.items;
      } else {
        if (top.found.has(top.name)) fail(`the name ${top.name} twice in an object`);
        top.found.set(top.name, held);
        space();
        if (text[at] === ",") {
          at += 1;
          top.name = name();
          break;
        }
        if (text[at] !== "}") fail("an object with no end");
        held = top.found;
      }
      at += 1;
      open.pop();
    }
  }
}

/** A text without the zeros at its end. */
function withoutZeros(text) {
  let end = text.length;
  while (end > 0 && text[end - 1] === "0") end -= 1;
  return text.slice(0, end);
}

function numberText(mantissa, exponent) {
  if (mantissa === 0n) return "0";
  if (exponent === 0n) return String(mantissa);
  // Zeros to the right of the digits are written, and never multiplied in.
  if (exponent < 0n) return String(mantissa) + "0".repeat(Number(-exponent));
  const sign = mantissa < 0n ? "-" : "";
  const size = mantissa < 0n ? -mantissa : mantissa;
  let shift = 9n + BigInt(String(size).length) - exponent;
  if (shift > 0n) shift = 0n;
  const unit = 10n ** (exponent + shift);
  const left = size / unit;
  const low = size % unit;
  if (low === 0n && shift === 0n) return `${sign}${left}`;
  return `${sign}${left}.` + withoutZeros(String(unit + low).slice(1)) + (shift === 0n ? "" : `e${shift}`);
}

function textJson(text) {
  let out = '"';
  for (const c of text) {
    if (c === '"') out += '\\"';
    else if (c === "\\") out += "\\\\";
    else if (c === "\n") out += "\\n";
    else if (c === "\r") out += "\\r";
    else if (c < " ") out += "\\u" + c.charCodeAt(0).toString(16).padStart(4, "0");
    else out += c;
  }
  return out + '"';
}

function scalarJson(j) {
  if (j === null) return "null";
  if (j === true) return "true";
  if (j === false) return "false";
  if (typeof j === "string") return textJson(j);
  if (typeof j === "bigint") return String(j);
  if (j instanceof Num) return numberText(j.mantissa, j.exponent);
  throw new TypeError("not JSON");
}

/** JSON as compact text, as Lean writes it: an object's names in order, and each number in one form. What is open
 * is kept in a list, not in calls, so that depth never ends in a RangeError. Writing has no limit of depth. */
export function writeJson(j) {
  const out = [];
  // Each array or object that is open: what it holds, an object's names in order, and how far the writing has come.
  const open = [];
  let held = j;
  for (;;) {
    if (Array.isArray(held)) {
      out.push("[");
      open.push({ held, names: null, at: 0 });
    } else if (held instanceof Map) {
      out.push("{");
      open.push({ held, names: [...held.keys()].sort(compareText), at: 0 });
    } else out.push(scalarJson(held));
    for (;;) {
      if (open.length === 0) return out.join("");
      const top = open[open.length - 1];
      if (top.at < (top.names ?? top.held).length) {
        if (top.at > 0) out.push(",");
        if (top.names === null) held = top.held[top.at];
        else {
          out.push(textJson(top.names[top.at]), ":");
          held = top.held.get(top.names[top.at]);
        }
        top.at += 1;
        break;
      }
      out.push(top.names === null ? "]" : "}");
      open.pop();
    }
  }
}

/** JSON as this runtime holds it, from JSON as JavaScript's own `JSON.parse` gives it. A number goes by its
 * shortest text, so one beyond 2^53 has already lost what it lost: read text with `parseJson` to lose nothing. */
export function jsonOf(native) {
  if (native === null || typeof native === "boolean" || typeof native === "string") return native;
  if (typeof native === "bigint") return new Num(native, 0n);
  if (typeof native === "number") {
    const found = Number.isFinite(native) ? numberOf(String(native)) : null;
    if (found === null) throw new Refused("not JSON: a number that isn't finite");
    return found;
  }
  if (native instanceof Num) return native;
  if (Array.isArray(native)) return native.map(jsonOf);
  if (native instanceof Map) return new Map([...native].map(([name, held]) => [name, jsonOf(held)]));
  if (typeof native === "object") return new Map(Object.entries(native).map(([name, held]) => [name, jsonOf(held)]));
  throw new Refused("not JSON");
}

function describe(j) {
  const text = writeJson(j);
  const points = Array.from(text);
  return points.length > 60 ? points.slice(0, 60).join("") + "…" : text;
}

function refuse(what, j) {
  throw new Refused(`expected ${what}, got ${describe(j)}`);
}
