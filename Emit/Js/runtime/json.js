
// JSON as Lean reads and writes it. A number keeps its own text: nothing passes through a JavaScript number.

/** A JSON number: `mantissa / 10 ** exponent`, the exponent zero or more. */
export class Num {
  constructor(mantissa, exponent) {
    this.mantissa = mantissa;
    this.exponent = exponent;
    Object.freeze(this);
  }

  /** The whole number this is, however it is written, or null when it has a fraction. */
  whole() {
    const unit = 10n ** BigInt(this.exponent);
    return this.mantissa % unit === 0n ? this.mantissa / unit : null;
  }
}

const JSON_NUMBER = /-?(?:0|[1-9][0-9]*)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]+))?/y;

/** The number a text writes as JSON writes one, or null. */
export function numberOf(text) {
  JSON_NUMBER.lastIndex = 0;
  const found = JSON_NUMBER.exec(text);
  if (found === null || found[0].length !== text.length) return null;
  return numberFound(found);
}

function numberFound(found) {
  const fraction = found[1] ?? "";
  const whole = found[0].slice(0, found[0].length - (found[2] === undefined ? 0 : found[2].length + 1)).replace(".", "");
  const mantissa = BigInt(whole);
  const exponent = BigInt(fraction.length) - BigInt(found[2] ?? "0");
  return exponent < 0n ? new Num(mantissa * 10n ** -exponent, 0) : new Num(mantissa, Number(exponent));
}

/** JSON from text, as Lean reads it: null, true or false, a string, a Num, an array, or a Map for an object. An
 * object with a name twice isn't read. Half of a surrogate pair that came without its other half is U+FFFD. */
export function parseJson(text) {
  let at = 0;
  const fail = (what) => {
    throw new Refused(`not JSON: ${what} at ${at}`);
  };
  const space = () => {
    while (at < text.length && " \t\n\r".includes(text[at])) at += 1;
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
  const value = () => {
    space();
    const c = text[at];
    if (c === '"') return string();
    if (c === "[") {
      at += 1;
      const items = [];
      space();
      if (text[at] === "]") {
        at += 1;
        return items;
      }
      for (;;) {
        items.push(value());
        space();
        if (text[at] === ",") at += 1;
        else if (text[at] === "]") {
          at += 1;
          return items;
        } else fail("an array with no end");
      }
    }
    if (c === "{") {
      at += 1;
      const found = new Map();
      space();
      if (text[at] === "}") {
        at += 1;
        return found;
      }
      for (;;) {
        space();
        if (text[at] !== '"') fail("a name that isn't a string");
        const name = string();
        if (found.has(name)) fail(`the name ${name} twice in an object`);
        space();
        if (text[at] !== ":") fail("a name with no colon");
        at += 1;
        found.set(name, value());
        space();
        if (text[at] === ",") at += 1;
        else if (text[at] === "}") {
          at += 1;
          return found;
        } else fail("an object with no end");
      }
    }
    for (const [word, held] of [["null", null], ["true", true], ["false", false]]) {
      if (text.startsWith(word, at)) {
        at += word.length;
        return held;
      }
    }
    JSON_NUMBER.lastIndex = at;
    const found = JSON_NUMBER.exec(text);
    if (found === null) fail("no value");
    at += found[0].length;
    return numberFound(found);
  };
  if (typeof text !== "string") throw new Refused("not JSON: no text");
  const found = value();
  space();
  if (at !== text.length) fail("more after the value");
  return found;
}

function numberText(mantissa, exponent) {
  if (mantissa === 0n) return "0";
  if (exponent === 0) return String(mantissa);
  const sign = mantissa < 0n ? "-" : "";
  const size = mantissa < 0n ? -mantissa : mantissa;
  const shift = Math.min(9 + String(size).length - exponent, 0);
  const unit = 10n ** BigInt(exponent + shift);
  const left = size / unit;
  const low = size % unit;
  if (low === 0n && shift === 0) return `${sign}${left}`;
  return `${sign}${left}.` + String(unit + low).slice(1).replace(/0+$/, "") + (shift ? `e${shift}` : "");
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

/** JSON as compact text, as Lean writes it: an object's names in order, and each number in one form. */
export function writeJson(j) {
  if (j === null) return "null";
  if (j === true) return "true";
  if (j === false) return "false";
  if (typeof j === "string") return textJson(j);
  if (typeof j === "bigint") return String(j);
  if (j instanceof Num) return numberText(j.mantissa, j.exponent);
  if (Array.isArray(j)) return "[" + j.map(writeJson).join(",") + "]";
  if (j instanceof Map) {
    const names = [...j.keys()].sort(compareText);
    return "{" + names.map((name) => textJson(name) + ":" + writeJson(j.get(name))).join(",") + "}";
  }
  throw new TypeError("not JSON");
}

/** JSON as this runtime holds it, from JSON as JavaScript's own `JSON.parse` gives it. A number goes by its
 * shortest text, so one beyond 2^53 has already lost what it lost: read text with `parseJson` to lose nothing. */
export function jsonOf(native) {
  if (native === null || typeof native === "boolean" || typeof native === "string") return native;
  if (typeof native === "bigint") return new Num(native, 0);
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
