
// Values to and from JSON, each by its type. A type is `read`, which takes JSON as `parseJson` gives it and refuses
// what isn't of the type; `write`, which gives JSON for `writeJson`; and `is`, whether a value is of the type, all
// the way down.

const EXACT = 9007199254740992n;

/** A whole number from JSON: a number with no fraction, or, beyond 2^53 either way, the text of its digits. */
function readInt(what, j) {
  if (j instanceof Num) {
    const whole = j.whole();
    return whole === null ? refuse(what, j) : whole;
  }
  if (typeof j === "string" && /^-?[0-9]+$/.test(j)) {
    const whole = BigInt(j);
    if (String(whole) !== j) return refuse(what, j);
    if (-EXACT <= whole && whole <= EXACT) return refuse(`${what} as a number`, j);
    return whole;
  }
  return refuse(what, j);
}

function writeInt(value) {
  return -EXACT <= value && value <= EXACT ? new Num(value, 0) : String(value);
}

export const boolCodec = Object.freeze({
  read: (j) => (typeof j === "boolean" ? j : refuse("a Bool", j)),
  write: (value) => value,
  is: (value) => typeof value === "boolean",
});

export const intCodec = Object.freeze({
  read: (j) => readInt(j instanceof Num ? "a whole number" : "an Int", j),
  write: writeInt,
  is: (value) => typeof value === "bigint",
});

export const textCodec = Object.freeze({
  read: (j) => (typeof j === "string" ? j : refuse("Text", j)),
  write: (value) => value,
  is: (value) => typeof value === "string" && value.isWellFormed(),
});

export const jsonCodec = Object.freeze({
  read: (j) => Json.from(j),
  write: (value) => value.tree(),
  is: (value) => value instanceof Json,
});

function sized(name, least, greatest) {
  const what = `${name}, from ${least} to ${greatest}`;
  return Object.freeze({
    read: (j) => {
      const whole = readInt(what, j);
      if (whole < least || whole > greatest) throw new Refused(`expected ${what}, got ${describe(j)}, which is outside it`);
      return whole;
    },
    write: writeInt,
    is: (value) => typeof value === "bigint" && least <= value && value <= greatest,
  });
}

export const int8Codec = sized("Int8", -128n, 127n);
export const int16Codec = sized("Int16", -32768n, 32767n);
export const int32Codec = sized("Int32", -2147483648n, 2147483647n);
export const int64Codec = sized("Int64", -9223372036854775808n, 9223372036854775807n);
export const uint8Codec = sized("UInt8", 0n, 255n);
export const uint16Codec = sized("UInt16", 0n, 65535n);
export const uint32Codec = sized("UInt32", 0n, 4294967295n);
export const uint64Codec = sized("UInt64", 0n, 18446744073709551615n);

/** A scalar whose JSON is the text its class reads and writes. */
function texted(kind, what) {
  return Object.freeze({
    read: (j) => {
      const found = typeof j === "string" ? kind.parse(j) : null;
      return found === null ? refuse(what, j) : found;
    },
    write: (value) => String(value),
    is: (value) => value instanceof kind,
  });
}

export const decimalCodec = texted(Decimal, 'Decimal, as digits with a point, like "12.50"');
export const dateCodec = texted(PlainDate, 'Date, as "2026-12-23"');
export const timeCodec = texted(PlainTime, 'Time, as "13:05:00" or "13:05:00.5"');
export const instantCodec = texted(Instant, 'Instant, as "2026-12-23T13:05:00Z", in years 1 to 9999');
export const durationCodec = texted(Duration, 'Duration, as "PT90S" or "-PT0.5S"');

function floated(format) {
  return Object.freeze({
    read: (j) => readFloat(format, j),
    write: (value) => writeFloat(format, value),
    is: (value) => isFloat(format, value),
  });
}

export const float32Codec = floated(FLOAT32);
export const float64Codec = floated(FLOAT64);

export const bytesCodec = Object.freeze({
  read: (j) => {
    const found = typeof j === "string" ? fromBase64(j) : null;
    return found === null ? refuse("Bytes, as Base64 with its padding", j) : found;
  },
  write: toBase64,
  is: (value) => value instanceof Uint8Array,
});

export const uuidCodec = Object.freeze({
  read: (j) => {
    const lowered = typeof j === "string" ? lower(j) : null;
    return lowered !== null && isUuid(lowered) ? lowered : refuse('Uuid, as "123e4567-e89b-12d3-a456-426614174000"', j);
  },
  write: (value) => value,
  is: isUuid,
});

export const uriCodec = Object.freeze({
  read: (j) => (isUri(j) ? j : refuse("Uri: a scheme, a colon, and no space or control character", j)),
  write: (value) => value,
  is: isUri,
});

export function listOf(item) {
  return Object.freeze({
    read: (j) => (Array.isArray(j) ? j.map(item.read) : refuse("a list", j)),
    write: (value) => value.map(item.write),
    is: (value) => Array.isArray(value) && value.every(item.is),
  });
}

/** An optional: null, or the value itself. */
export function optionalOf(inner) {
  return Object.freeze({
    optional: true,
    read: (j) => (j === null ? null : inner.read(j)),
    write: (value) => (value === null ? null : inner.write(value)),
    is: (value) => value === null || inner.is(value),
  });
}

/** An optional of what may itself be null: null, or the value in a Some. */
export function someOf(inner) {
  return Object.freeze({
    optional: true,
    read: (j) => (j === null ? null : new Some(inner.read(j))),
    write: (value) => (value === null ? null : inner.write(value.value)),
    is: (value) => value === null || (value instanceof Some && inner.is(value.value)),
  });
}

/** The pairs in the order of their keys. A key that is there twice is refused. */
function inOrder(what, pairs) {
  const sorted = [];
  for (const pair of pairs) {
    let at = 0;
    while (at < sorted.length && compare(sorted[at][0], pair[0]) < 0) at += 1;
    if (at < sorted.length && compare(sorted[at][0], pair[0]) === 0) throw new Refused(`${what} appears twice`);
    sorted.splice(at, 0, pair);
  }
  return sorted;
}

function ascending(keys) {
  return keys.every((key, at) => at === 0 || compare(keys[at - 1], key) < 0);
}

/** A set: an array, read in any order and written in the order of its elements. */
export function setOf(item) {
  return Object.freeze({
    read: (j) => {
      if (!Array.isArray(j)) return refuse("a set as an array", j);
      return new Set(inOrder("the element", j.map((each) => [item.read(each)])).map((pair) => pair[0]));
    },
    write: (value) => [...value].sort(compare).map(item.write),
    is: (value) => value instanceof Set && [...value].every(item.is) && ascending([...value]),
  });
}

/** A map. One whose key is text is an object. Any other is an array of `{"key": …, "value": …}`. Each is read in
 * any order and written in the order of its keys. */
export function mapOf(key, held, textKey) {
  return Object.freeze({
    read: (j) => {
      let pairs;
      if (textKey) {
        if (!(j instanceof Map)) return refuse("a map as an object", j);
        pairs = [...j].map(([name, each]) => [key.read(name), held.read(each)]);
      } else {
        if (!Array.isArray(j)) return refuse("a map as an array of keys and values", j);
        pairs = j.map((each) => {
          if (!(each instanceof Map) || !each.has("key")) return refuse("an object with a key and a value", each);
          if (!each.has("value")) throw new Refused("the value is missing");
          return [key.read(each.get("key")), held.read(each.get("value"))];
        });
      }
      return new Map(inOrder("the key", pairs));
    },
    write: (value) => {
      const pairs = [...value].sort((x, y) => compare(x[0], y[0]));
      if (textKey) return new Map(pairs.map(([k, v]) => [key.write(k), held.write(v)]));
      return pairs.map(([k, v]) => new Map([["key", key.write(k)], ["value", held.write(v)]]));
    },
    is: (value) => value instanceof Map && [...value].every(([k, v]) => key.is(k) && held.is(v)) && ascending([...value.keys()]),
  });
}

/** A record: an object. `fields` gives each field's name in the flow, its name in the class, and its type. A field
 * that is optional may be left out. */
export function recordOf(kind, fields) {
  return Object.freeze({
    read: (j) => {
      if (!(j instanceof Map)) return refuse("an object", j);
      const found = {};
      for (const [name, field, type] of fields) {
        if (j.has(name)) found[field] = type.read(j.get(name));
        else if (type.optional) found[field] = null;
        else throw new Refused(`the field ${name} is missing`);
      }
      return new kind(found);
    },
    write: (value) => new Map(fields.map(([name, field, type]) => [name, type.write(value[field])])),
    is: (value) => typeof value === "object" && value !== null && Object.getPrototypeOf(value) === kind.prototype
      && fields.every(([, field, type]) => type.is(value[field])),
  });
}

/** A union: `{"tag": "Summarise", "value": …}`, the value left out when the case carries nothing. `cases` gives each
 * case's name, its class, and the type of what it carries, or null. */
export function unionOf(cases) {
  return Object.freeze({
    read: (j) => {
      const tag = j instanceof Map ? j.get("tag") : undefined;
      if (typeof tag !== "string") return refuse(`an object with a tag, one of ${cases.map((c) => c[0]).join(", ")}`, j);
      const found = cases.find((c) => c[0] === tag);
      if (found === undefined) throw new Refused(`unknown case ${tag}: expected one of ${cases.map((c) => c[0]).join(", ")}`);
      const [, kind, type] = found;
      if (type === null) return new kind();
      if (!j.has("value")) throw new Refused(`the case ${tag} needs a value`);
      return new kind(type.read(j.get("value")));
    },
    write: (value) => {
      const [name, , type] = cases.find((c) => Object.getPrototypeOf(value) === c[1].prototype);
      return type === null ? new Map([["tag", name]]) : new Map([["tag", name], ["value", type.write(value.value)]]);
    },
    is: (value) => typeof value === "object" && value !== null
      && cases.some(([, kind, type]) => Object.getPrototypeOf(value) === kind.prototype && (type === null || type.is(value.value))),
  });
}

/** How a run rested, as `flow run` prints it. `codec` is the package's: its `inputs`, `outputs`, `endings` and
 * `provided`. */
export function restToJson(codec, rest) {
  const key = `${rest.flow}/${rest.node}`;
  if (rest instanceof Ended) {
    const j = new Map([["ended", rest.node], ["case", rest.case]]);
    const type = codec.endings.get(`${key}/${rest.case}`);
    if (type !== undefined) j.set("value", type.write(rest.value));
    return j;
  }
  if (rest instanceof HandedOff) return new Map([["handedOff", rest.node], ["input", codec.inputs.get(key).write(rest.input)]]);
  if (rest instanceof NoEdge) {
    return new Map([["noEdge", rest.node], ["matching", [...rest.matching]], ["output", codec.outputs.get(key).write(rest.output)]]);
  }
  if (rest instanceof Waiting) return new Map([["waiting", rest.node]]);
  if (rest instanceof Unanswered) return new Map([["unanswered", rest.node], ["input", codec.inputs.get(key).write(rest.input)]]);
  if (rest instanceof UnansweredCall) {
    const params = codec.provided.get(rest.interface).params;
    const written = new Map(params.map(([name, type], at) => [name, type.write(rest.arguments[at])]));
    return new Map([["unanswered", rest.interface], ["node", rest.node], ["in", written]]);
  }
  throw new TypeError("not a rest");
}
