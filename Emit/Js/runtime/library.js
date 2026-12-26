
// The provided interfaces the runtime answers, each with what every JavaScript has. Nothing is proved of an answer:
// the package's tests hold each to its interface's type and contract.

/** The regular expression a text writes, as JavaScript reads one, in Unicode mode. One it can't read has no answer. */
function expression(name, given, flags) {
  try {
    return new RegExp(given[0], flags);
  } catch (fault) {
    if (fault instanceof SyntaxError) throw new NoAnswer(name, given);
    throw fault;
  }
}

/** regex.matches: whether the pattern is found anywhere in the text. */
export function regexMatches(pattern, text) {
  return expression("regex.matches", [pattern, text], "u").test(text);
}

/** regex.replace: the text with each match become the replacement, in which `$1` and `$&` mean what JavaScript's
 * `replace` says. */
export function regexReplace(pattern, text, replacement) {
  return text.replace(expression("regex.replace", [pattern, text, replacement], "gu"), replacement).toWellFormed();
}

/** float.add and the rest: IEEE 754 arithmetic, which a JavaScript number does. */
export function floatAdd(a, b) {
  return a + b;
}

export function floatSub(a, b) {
  return a - b;
}

export function floatMul(a, b) {
  return a * b;
}

export function floatDiv(a, b) {
  return a / b;
}

export function floatSqrt(x) {
  return Math.sqrt(x);
}

/** float.of_decimal: the nearest float, ties to even. One past the greatest is an infinity. */
export function floatOfDecimal(d) {
  if (d.unscaled === 0n) return 0;
  const value = fromBits(FLOAT64, nearestBits(FLOAT64, d.unscaled < 0n ? -d.unscaled : d.unscaled, 10n ** d.scale));
  return d.unscaled < 0n ? -value : value;
}

/** float.to_decimal: the float's exact value at `scale` places, rounded as the mode says, or null for what is no
 * number. A scale below 0 is 0. `modes` gives the class of each way to round. */
export function floatToDecimal(modes, x, scale, mode) {
  if (!Number.isFinite(x)) return null;
  const places = scale < 0n ? 0n : scale;
  if (x === 0) return new Decimal(0n, places);
  const bits = toBits(FLOAT64, Math.abs(x));
  const fraction = bits & ((1n << 52n) - 1n);
  const biased = bits >> 52n;
  const mantissa = biased === 0n ? fraction : fraction + (1n << 52n);
  const exponent = (biased === 0n ? 1n : biased) - 1075n;
  const num = (exponent < 0n ? mantissa : mantissa << exponent) * (x < 0 ? -1n : 1n);
  const den = exponent < 0n ? 1n << -exponent : 1n;
  return new Decimal(roundDiv(modes, num * 10n ** places, den, mode), places);
}

const SHA256_K = new Uint32Array([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01,
  0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
  0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08,
  0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]);

/** hash.sha256: the SHA-256 of the bytes, FIPS 180-4, in the runtime's own code. */
export function sha256(data) {
  const padded = new Uint8Array((((data.length + 8) >> 6) + 1) << 6);
  padded.set(data);
  padded[data.length] = 0x80;
  const view = new DataView(padded.buffer);
  view.setUint32(padded.length - 8, Math.floor(data.length / 0x20000000));
  view.setUint32(padded.length - 4, (data.length << 3) >>> 0);
  const h = new Uint32Array([0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]);
  const w = new Uint32Array(64);
  const rotr = (x, n) => (x >>> n) | (x << (32 - n));
  for (let at = 0; at < padded.length; at += 64) {
    for (let i = 0; i < 16; i += 1) w[i] = view.getUint32(at + 4 * i);
    for (let i = 16; i < 64; i += 1) {
      const s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >>> 3);
      const s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >>> 10);
      w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
    }
    let [a, b, c, d, e, f, g, hh] = h;
    for (let i = 0; i < 64; i += 1) {
      const s1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
      const t1 = (hh + s1 + ((e & f) ^ (~e & g)) + SHA256_K[i] + w[i]) >>> 0;
      const s0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
      const t2 = (s0 + ((a & b) ^ (a & c) ^ (b & c))) >>> 0;
      [hh, g, f, e, d, c, b, a] = [g, f, e, (d + t1) >>> 0, c, b, a, (t1 + t2) >>> 0];
    }
    [a, b, c, d, e, f, g, hh].forEach((word, i) => {
      h[i] = (h[i] + word) >>> 0;
    });
  }
  const out = new Uint8Array(32);
  h.forEach((word, i) => new DataView(out.buffer).setUint32(4 * i, word));
  return out;
}

// Time zones, by the system's own data, through Intl.

const ZONE_FORMATS = new Map();
// Before this, the year 1000, every zone keeps the offset it had then: its local mean time.
const EARLIEST_PROBE = -30610224000;

/** The zones whose names Intl gives in the case IANA writes them, by the name in lower case. */
let zoneNames = null;

/** Whether a text is a zone's name as IANA writes one: `UTC`, or an area, a `/` and a place, each part starting
 * with a capital letter. An offset such as `+01:00`, an abbreviation such as `EST`, and a name in another case are
 * not. Intl takes all of those and tells none apart from a name, so this is asked first. A name Intl lists is held
 * to the case it is listed in. One it knows only as another name for a zone, such as `Asia/Kolkata`, is held to its
 * capitals alone. */
function isZoneName(zone) {
  if (zone === "UTC") return true;
  const parts = zone.split("/");
  if (parts.length < 2) return false;
  for (const part of parts) {
    const first = part.charCodeAt(0);
    if (!(first >= 65 && first <= 90)) return false;
  }
  if (zoneNames === null) zoneNames = new Map(Intl.supportedValuesOf("timeZone").map((name) => [lower(name), name]));
  const listed = zoneNames.get(lower(zone));
  return listed === undefined || listed === zone;
}

/** How many seconds a zone's clocks are ahead of UTC at a moment, which is seconds from 1970. What isn't a zone's
 * name, and a zone the system's data doesn't have, throws RangeError. */
function offsetAt(zone, seconds) {
  let format = ZONE_FORMATS.get(zone);
  if (format === undefined) {
    if (!isZoneName(zone)) throw new RangeError("not a zone's name");
    format = new Intl.DateTimeFormat("en-US", {
      timeZone: zone, calendar: "iso8601", numberingSystem: "latn", hourCycle: "h23",
      year: "numeric", month: "numeric", day: "numeric", hour: "numeric", minute: "numeric", second: "numeric",
    });
    ZONE_FORMATS.set(zone, format);
  }
  const probe = seconds < EARLIEST_PROBE ? EARLIEST_PROBE : seconds;
  const found = {};
  for (const part of format.formatToParts(new Date(probe * 1000))) {
    if (/^-?[0-9]{1,9}$/.test(part.value)) found[part.type] = BigInt(part.value);
  }
  const local = daysOf(found.year, found.month, found.day) * 86400n + found.hour * 3600n + found.minute * 60n + found.second;
  return Number(local) - probe;
}

/** zone.to_local: the day and the time of day a zone's clocks show at an instant, or null for a zone the system's
 * data doesn't have, and for a local day outside years 1 to 9999. `kind` is the class of the result. */
export function zoneToLocal(kind, at, zone) {
  try {
    const offset = offsetAt(zone, Number(fdiv(at.nanos, NANOS_PER_SECOND)));
    const local = at.nanos + BigInt(offset) * NANOS_PER_SECOND;
    const days = fdiv(local, NANOS_PER_DAY);
    return PlainDate.holds(days) ? new kind({ date: new PlainDate(days), time: new PlainTime(fmod(local, NANOS_PER_DAY)) }) : null;
  } catch (fault) {
    if (fault instanceof RangeError) return null;
    throw fault;
  }
}

/** The instants at which a zone's clocks show a local time: none where the clocks go forward over it, two where they
 * go back over it, and one otherwise. */
function instantsOf(date, time, zone) {
  const wall = Number(date.days) * 86400 + Number(time.nanos / NANOS_PER_SECOND);
  const found = [];
  for (const guess of [wall - 86400, wall + 86400]) {
    const offset = offsetAt(zone, guess);
    if (offsetAt(zone, wall - offset) !== offset) continue;
    const nanos = (date.days * 86400n - BigInt(offset)) * NANOS_PER_SECOND + time.nanos;
    if (Instant.holds(nanos) && !found.includes(nanos)) found.push(nanos);
  }
  return found.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
}

function zoneToInstant(date, time, zone, later) {
  try {
    const found = instantsOf(date, time, zone);
    return found.length === 0 ? null : new Instant(later ? found[found.length - 1] : found[0]);
  } catch (fault) {
    if (fault instanceof RangeError) return null;
    throw fault;
  }
}

/** zone.to_instant: the instant of a local time in a zone. Where the zone's clocks go back, a local time comes
 * twice, and this gives the earlier. Where they go forward, a local time is skipped, and this gives null, as it does
 * for a zone the system's data doesn't have. */
export function zoneToInstantEarlier(date, time, zone) {
  return zoneToInstant(date, time, zone, false);
}

/** zone.to_instant, giving the later instant of a local time that comes twice. */
export function zoneToInstantLater(date, time, zone) {
  return zoneToInstant(date, time, zone, true);
}

// DEFLATE, RFC 1951, with no header, in the runtime's own code.

const LENGTH_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LENGTH_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DISTANCE_BASE = [
  1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289,
  16385, 24577,
];
const DISTANCE_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

/** Writes bits, the least significant first, as DEFLATE packs them. */
class BitWriter {
  constructor() {
    this.bytes = [];
    this.held = 0;
    this.count = 0;
  }

  bits(value, count) {
    for (let at = 0; at < count; at += 1) {
      this.held |= ((value >>> at) & 1) << this.count;
      this.count += 1;
      if (this.count === 8) {
        this.bytes.push(this.held);
        this.held = 0;
        this.count = 0;
      }
    }
  }

  /** A Huffman code, whose bits go in from its most significant. */
  code(value, count) {
    for (let at = count - 1; at >= 0; at -= 1) this.bits((value >>> at) & 1, 1);
  }

  /** A literal or a length, in the fixed code. */
  symbol(symbol) {
    if (symbol < 144) this.code(0x30 + symbol, 8);
    else if (symbol < 256) this.code(0x190 + symbol - 144, 9);
    else if (symbol < 280) this.code(symbol - 256, 7);
    else this.code(0xc0 + symbol - 280, 8);
  }

  done() {
    if (this.count > 0) this.bytes.push(this.held);
    return Uint8Array.from(this.bytes);
  }
}

/** compress.deflate: the bytes as one raw DEFLATE stream, in a single block of the fixed code. A run of three or
 * more bytes that came before, within 32,768, is written as its length and how far back it is. */
export function deflate(data) {
  const out = new BitWriter();
  out.bits(1, 1);
  out.bits(1, 2);
  const seen = new Map();
  let at = 0;
  while (at < data.length) {
    let length = 0;
    let distance = 0;
    if (at + 2 < data.length) {
      const key = (data[at] << 16) | (data[at + 1] << 8) | data[at + 2];
      const before = seen.get(key);
      if (before !== undefined && at - before <= 32768) {
        length = 3;
        while (length < 258 && at + length < data.length && data[before + length] === data[at + length]) length += 1;
        distance = at - before;
      }
      seen.set(key, at);
    }
    if (length === 0) {
      out.symbol(data[at]);
      at += 1;
      continue;
    }
    let code = LENGTH_BASE.length - 1;
    while (LENGTH_BASE[code] > length) code -= 1;
    out.symbol(257 + code);
    out.bits(length - LENGTH_BASE[code], LENGTH_EXTRA[code]);
    code = DISTANCE_BASE.length - 1;
    while (DISTANCE_BASE[code] > distance) code -= 1;
    out.code(code, 5);
    out.bits(distance - DISTANCE_BASE[code], DISTANCE_EXTRA[code]);
    for (let step = 1; step < length; step += 1) {
      if (at + step + 2 < data.length) seen.set((data[at + step] << 16) | (data[at + step + 1] << 8) | data[at + step + 2], at + step);
    }
    at += length;
  }
  out.symbol(256);
  return out.done();
}

/** What says a stream isn't DEFLATE. */
class NotDeflate extends Error {}

/** A Huffman code, from the length of each symbol's code: how many codes there are of each length, and the symbols
 * in the order of their codes. */
function huffman(lengths) {
  const counts = new Array(16).fill(0);
  for (const length of lengths) counts[length] += 1;
  counts[0] = 0;
  let left = 1;
  for (let length = 1; length < 16; length += 1) {
    left = left * 2 - counts[length];
    if (left < 0) throw new NotDeflate();
  }
  const offsets = new Array(16).fill(0);
  for (let length = 1; length < 15; length += 1) offsets[length + 1] = offsets[length] + counts[length];
  const symbols = [];
  lengths.forEach((length, symbol) => {
    if (length !== 0) {
      symbols[offsets[length]] = symbol;
      offsets[length] += 1;
    }
  });
  return { counts, symbols };
}

const FIXED_LITERALS = huffman([...new Array(144).fill(8), ...new Array(112).fill(9), ...new Array(24).fill(7), ...new Array(8).fill(8)]);
const FIXED_DISTANCES = huffman(new Array(30).fill(5));
const CODE_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/** The most bytes `inflate` gives: 64 MiB. A few bytes of a stream can ask for any number. */
export const INFLATE_LIMIT = 64 * 1024 * 1024;

/** compress.inflate: the bytes one whole raw DEFLATE stream holds, or null for bytes that aren't one. A stream that
 * holds more than `limit` bytes has no answer: NoAnswer is thrown, and a run rests there. */
export function inflate(data, limit = INFLATE_LIMIT) {
  let at = 0;
  let held = 0;
  let count = 0;
  const bits = (wanted) => {
    let value = 0;
    for (let got = 0; got < wanted; got += 1) {
      if (count === 0) {
        if (at >= data.length) throw new NotDeflate();
        held = data[at];
        at += 1;
        count = 8;
      }
      value |= (held & 1) << got;
      held >>= 1;
      count -= 1;
    }
    return value;
  };
  const decode = (table) => {
    let code = 0;
    let first = 0;
    let index = 0;
    for (let length = 1; length < 16; length += 1) {
      code |= bits(1);
      const here = table.counts[length];
      if (code - here < first) return table.symbols[index + (code - first)];
      index += here;
      first = (first + here) * 2;
      code *= 2;
    }
    throw new NotDeflate();
  };
  let out = new Uint8Array(Math.min(limit, Math.max(1024, data.length * 4)));
  let size = 0;
  const put = (byte) => {
    if (size === out.length) {
      if (size >= limit) throw new NoAnswer("compress.inflate", [data]);
      const grown = new Uint8Array(Math.min(limit, Math.max(1024, size * 2)));
      grown.set(out);
      out = grown;
    }
    out[size] = byte;
    size += 1;
  };
  try {
    for (let last = false; !last; ) {
      last = bits(1) === 1;
      const kind = bits(2);
      if (kind === 0) {
        count = 0;
        if (at + 4 > data.length) throw new NotDeflate();
        const length = data[at] | (data[at + 1] << 8);
        if ((data[at + 2] | (data[at + 3] << 8)) !== (~length & 0xffff)) throw new NotDeflate();
        at += 4;
        if (at + length > data.length) throw new NotDeflate();
        for (let step = 0; step < length; step += 1) put(data[at + step]);
        at += length;
        continue;
      }
      if (kind === 3) throw new NotDeflate();
      let literals = FIXED_LITERALS;
      let distances = FIXED_DISTANCES;
      if (kind === 2) {
        const literalCount = bits(5) + 257;
        const distanceCount = bits(5) + 1;
        const codeCount = bits(4) + 4;
        if (literalCount > 286 || distanceCount > 30) throw new NotDeflate();
        const codeLengths = new Array(19).fill(0);
        for (let step = 0; step < codeCount; step += 1) codeLengths[CODE_ORDER[step]] = bits(3);
        const codes = huffman(codeLengths);
        const lengths = [];
        while (lengths.length < literalCount + distanceCount) {
          const symbol = decode(codes);
          if (symbol === undefined) throw new NotDeflate();
          if (symbol < 16) lengths.push(symbol);
          else {
            let again = 0;
            let repeat = 0;
            if (symbol === 16) {
              if (lengths.length === 0) throw new NotDeflate();
              again = lengths[lengths.length - 1];
              repeat = 3 + bits(2);
            } else repeat = symbol === 17 ? 3 + bits(3) : 11 + bits(7);
            if (lengths.length + repeat > literalCount + distanceCount) throw new NotDeflate();
            for (let step = 0; step < repeat; step += 1) lengths.push(again);
          }
        }
        if (lengths[256] === 0) throw new NotDeflate();
        literals = huffman(lengths.slice(0, literalCount));
        distances = huffman(lengths.slice(literalCount));
      }
      for (;;) {
        const symbol = decode(literals);
        if (symbol === undefined) throw new NotDeflate();
        if (symbol === 256) break;
        if (symbol < 256) {
          put(symbol);
          continue;
        }
        if (symbol > 285) throw new NotDeflate();
        const length = LENGTH_BASE[symbol - 257] + bits(LENGTH_EXTRA[symbol - 257]);
        const code = decode(distances);
        if (code === undefined || code > 29) throw new NotDeflate();
        const distance = DISTANCE_BASE[code] + bits(DISTANCE_EXTRA[code]);
        if (distance > size) throw new NotDeflate();
        for (let step = 0; step < length; step += 1) put(out[size - distance]);
      }
    }
  } catch (fault) {
    if (fault instanceof NotDeflate) return null;
    throw fault;
  }
  // Nothing may follow the stream but the bits that fill its last byte.
  return at === data.length ? out.slice(0, size) : null;
}
