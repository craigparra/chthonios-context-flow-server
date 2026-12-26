
// The scalar types. A whole number is a bigint, and so is every count of days and nanoseconds.

function fdiv(a, b) {
  const q = a / b;
  return a % b !== 0n && (a < 0n) !== (b < 0n) ? q - 1n : q;
}

function fmod(a, b) {
  return a - fdiv(a, b) * b;
}

function digits(number, width) {
  return String(number).padStart(width, "0");
}

/** An exact decimal: `unscaled / 10 ** scale`. `1.0` and `1.00` are two values, as they are two texts. */
export class Decimal {
  constructor(unscaled, scale) {
    if (typeof unscaled !== "bigint" || typeof scale !== "bigint" || scale < 0n) throw new RangeError("not a Decimal");
    this.unscaled = unscaled;
    this.scale = scale;
    Object.freeze(this);
  }

  /** The decimal a text writes, or null: digits, with a point and more digits if there are any after it. */
  static parse(text) {
    const found = /^(-?)(0|[1-9][0-9]*)(?:\.([0-9]+))?$/.exec(text);
    if (found === null || found[0].length !== text.length) return null;
    const fraction = found[3] ?? "";
    const number = BigInt(found[2] + fraction);
    if (found[1] && number === 0n) return null;
    return new Decimal(found[1] ? -number : number, BigInt(fraction.length));
  }

  static of(text) {
    const found = typeof text === "string" ? Decimal.parse(text) : null;
    if (found === null) throw new Refused('expected a Decimal, as digits with a point, like "12.50"');
    return found;
  }

  toString() {
    const size = this.unscaled < 0n ? -this.unscaled : this.unscaled;
    const all = String(size).padStart(Number(this.scale) + 1, "0");
    const whole = all.slice(0, all.length - Number(this.scale));
    const fraction = all.slice(all.length - Number(this.scale));
    return (this.unscaled < 0n ? "-" : "") + whole + (this.scale ? "." + fraction : "");
  }

  /** Both numbers at the larger scale. */
  beside(other) {
    const scale = this.scale > other.scale ? this.scale : other.scale;
    return [this.unscaled * 10n ** (scale - this.scale), other.unscaled * 10n ** (scale - other.scale), scale];
  }

  add(other) {
    const [a, b, scale] = this.beside(other);
    return new Decimal(a + b, scale);
  }

  sub(other) {
    const [a, b, scale] = this.beside(other);
    return new Decimal(a - b, scale);
  }

  mul(other) {
    return new Decimal(this.unscaled * other.unscaled, this.scale + other.scale);
  }

  /** By the number: 1.0 and 1.00 compare as the same, though they are two values. */
  compare(other) {
    const [a, b] = this.beside(other);
    return a < b ? -1 : a > b ? 1 : 0;
  }
}

// Floats. A float is a JavaScript number, and a Float32 is one that 32 bits hold. JSON keeps the bits: the number
// nearest the text is read, and the fewest digits that read back are written.

const FLOAT64 = Object.freeze({ name: "Float64", exponentBits: 11n, fractionBits: 52n, digits: 17 });
const FLOAT32 = Object.freeze({ name: "Float32", exponentBits: 8n, fractionBits: 23n, digits: 9 });

function bitLength(n) {
  return BigInt(n.toString(2).length);
}

function roundHalfEven(p, q) {
  const d = p / q;
  const r = p % q;
  if (2n * r < q) return d;
  if (q < 2n * r) return d + 1n;
  return d % 2n === 0n ? d : d + 1n;
}

function infinityBits(format) {
  return ((1n << format.exponentBits) - 1n) << format.fractionBits;
}

/** The bits of the float nearest `num / den`, a number above zero, ties to even. Past the greatest float,
 * infinity's. */
function nearestBits(format, num, den) {
  const bias = (1n << (format.exponentBits - 1n)) - 1n;
  const fraction = format.fractionBits;
  let exponent = bitLength(num) - bitLength(den);
  if (exponent >= 0n ? num < den << exponent : num << -exponent < den) exponent -= 1n;
  if (exponent < 1n - bias) exponent = 1n - bias;
  const shift = fraction - exponent;
  let mantissa = shift >= 0n ? roundHalfEven(num << shift, den) : roundHalfEven(num, den << -shift);
  if (mantissa >> (fraction + 1n)) {
    mantissa >>= 1n;
    exponent += 1n;
  }
  if (exponent > bias) return infinityBits(format);
  if (mantissa >> fraction === 0n) return mantissa;
  return ((exponent + bias) << fraction) | (mantissa - (1n << fraction));
}

function nearestScaled(format, d, k) {
  return k < 0n ? nearestBits(format, d, 10n ** -k) : nearestBits(format, d * 10n ** k, 1n);
}

const SCRATCH = new DataView(new ArrayBuffer(8));

function fromBits(format, bits) {
  if (format === FLOAT64) {
    SCRATCH.setBigUint64(0, bits);
    return SCRATCH.getFloat64(0);
  }
  SCRATCH.setUint32(0, Number(bits));
  return SCRATCH.getFloat32(0);
}

function toBits(format, value) {
  if (format === FLOAT64) {
    SCRATCH.setFloat64(0, value);
    return SCRATCH.getBigUint64(0);
  }
  SCRATCH.setFloat32(0, value);
  return BigInt(SCRATCH.getUint32(0));
}

function isFloat(format, value) {
  return typeof value === "number" && (format === FLOAT64 || Number.isNaN(value) || Math.fround(value) === value);
}

/** The float nearest a JSON number, ties to even. One past the greatest float is refused. */
function floatOfNum(format, n) {
  if (n.mantissa === 0n) return 0;
  const size = n.mantissa < 0n ? -n.mantissa : n.mantissa;
  // A number below 2^-1100 is nearest zero in either format. One with this many places is below it, whatever its
  // digits, since ten to the places is more than two to them: so ten to the places is never made for it.
  if (n.exponent > BigInt(size.toString(16).length) * 4n + 1100n) return n.mantissa < 0n ? -0 : 0;
  // A number of 400 digits or more is past the greatest float in either format, so ten to them is never made.
  if (n.exponent < -400n) throw new Refused(`the number ${describe(n)} is too large for ${format.name}`);
  const bits = n.exponent < 0n ? nearestBits(format, size * 10n ** -n.exponent, 1n) : nearestBits(format, size, 10n ** n.exponent);
  if (bits === infinityBits(format)) throw new Refused(`the number ${describe(n)} is too large for ${format.name}`);
  const value = fromBits(format, bits);
  return n.mantissa < 0n ? -value : value;
}

function readFloat(format, j) {
  if (j instanceof Num) return floatOfNum(format, j);
  if (j === "NaN") return NaN;
  if (j === "Infinity") return Infinity;
  if (j === "-Infinity") return -Infinity;
  if (j === "-0.0") return -0;
  return refuse(`${format.name}: a number, "NaN", "Infinity", "-Infinity" or "-0.0"`, j);
}

/** `num / den` divided by `10 ** k`, to the nearest whole number. */
function scaled(num, den, k) {
  return k < 0n ? roundHalfEven(num * 10n ** -k, den) : roundHalfEven(num, den * 10n ** k);
}

/** `d` and `k` with `num / den` nearest `d * 10 ** k`, where `d` has `n` digits. */
function digitsAt(num, den, n) {
  const lg = bitLength(num) - bitLength(den);
  let k = fdiv(lg * 30103n, 100000n) + 1n - n;
  let d = scaled(num, den, k);
  for (let turn = 0; turn < 6; turn += 1) {
    if (10n ** n <= d) {
      k += 1n;
      d = scaled(num, den, k);
    } else if (d < 10n ** (n - 1n)) {
      k -= 1n;
      d = scaled(num, den, k);
    }
  }
  return [d, k];
}

/** A number with the fewest digits that read back to the float, or the text of what no number is. */
function writeFloat(format, value) {
  if (Number.isNaN(value)) return "NaN";
  if (value === Infinity) return "Infinity";
  if (value === -Infinity) return "-Infinity";
  if (value === 0) return Object.is(value, -0) ? "-0.0" : new Num(0n, 0n);
  const negative = value < 0;
  const bits = toBits(format, negative ? -value : value);
  const fraction = bits & ((1n << format.fractionBits) - 1n);
  const biased = bits >> format.fractionBits;
  const bias = (1n << (format.exponentBits - 1n)) - 1n;
  const mantissa = biased === 0n ? fraction : fraction + (1n << format.fractionBits);
  const exponent = (biased === 0n ? 1n : biased) - bias - format.fractionBits;
  const num = exponent < 0n ? mantissa : mantissa << exponent;
  const den = exponent < 0n ? 1n << -exponent : 1n;
  let found = null;
  for (let n = 1n; n < BigInt(format.digits) && found === null; n += 1n) {
    const [d, k] = digitsAt(num, den, n);
    if (nearestScaled(format, d, k) === bits) found = [d, k];
  }
  const [d, k] = found ?? digitsAt(num, den, BigInt(format.digits));
  const signed = negative ? -d : d;
  return k < 0n ? new Num(signed, -k) : new Num(signed * 10n ** k, 0n);
}

function floatOf(format, text) {
  if (text === "NaN" || text === "Infinity" || text === "-Infinity" || text === "-0.0") return readFloat(format, text);
  const found = typeof text === "string" ? numberOf(text) : null;
  if (found === null) throw new Refused(`expected ${format.name} as a number`);
  return floatOfNum(format, found);
}

/** The Float64 a literal's text names: a number as JSON writes one, or NaN, Infinity, -Infinity or -0.0. */
export function float64Of(text) {
  return floatOf(FLOAT64, text);
}

export function float32Of(text) {
  return floatOf(FLOAT32, text);
}

// The calendar. Every day is 86,400 seconds.

const NANOS_PER_SECOND = 1000000000n;
const NANOS_PER_DAY = 86400n * NANOS_PER_SECOND;

function daysIn(year, month) {
  if (month === 2n) return (year % 4n === 0n && year % 100n !== 0n) || year % 400n === 0n ? 29n : 28n;
  return month === 4n || month === 6n || month === 9n || month === 11n ? 30n : 31n;
}

/** The day number of a date, from 1970-01-01. The year is counted from March, so the leap day comes last. */
function daysOf(year, month, day) {
  const y = month <= 2n ? year - 1n : year;
  const era = fdiv(y, 400n);
  const yearOfEra = y - era * 400n;
  const monthFromMarch = month > 2n ? month - 3n : month + 9n;
  const dayOfYear = (153n * monthFromMarch + 2n) / 5n + day - 1n;
  const dayOfEra = yearOfEra * 365n + yearOfEra / 4n - yearOfEra / 100n + dayOfYear;
  return era * 146097n + dayOfEra - 719468n;
}

/** The year, month and day of a day number. */
function civil(dayNumber) {
  const days = dayNumber + 719468n;
  const era = fdiv(days, 146097n);
  const dayOfEra = days - era * 146097n;
  const yearOfEra = (dayOfEra - dayOfEra / 1460n + dayOfEra / 36524n - dayOfEra / 146096n) / 365n;
  const dayOfYear = dayOfEra - (365n * yearOfEra + yearOfEra / 4n - yearOfEra / 100n);
  const monthFromMarch = (5n * dayOfYear + 2n) / 153n;
  const day = dayOfYear - (153n * monthFromMarch + 2n) / 5n + 1n;
  const month = monthFromMarch < 10n ? monthFromMarch + 3n : monthFromMarch - 9n;
  return [yearOfEra + era * 400n + (month <= 2n ? 1n : 0n), month, day];
}

/** A point and the nanoseconds without zeros at the end, or nothing when there are none. */
function fractionText(nanos) {
  return nanos === 0n ? "" : "." + digits(nanos, 9).replace(/0+$/, "");
}

function dateText(days) {
  const [year, month, day] = civil(days);
  return `${digits(year, 4)}-${digits(month, 2)}-${digits(day, 2)}`;
}

function timeText(nanos) {
  const seconds = nanos / NANOS_PER_SECOND;
  return `${digits(seconds / 3600n, 2)}:${digits((seconds / 60n) % 60n, 2)}:${digits(seconds % 60n, 2)}` + fractionText(nanos % NANOS_PER_SECOND);
}

function instantText(nanos) {
  return dateText(fdiv(nanos, NANOS_PER_DAY)) + "T" + timeText(fmod(nanos, NANOS_PER_DAY)) + "Z";
}

/** Seconds only: PT90S, PT0.5S, -PT1S. A day or a month isn't a fixed length. */
function durationText(nanos) {
  const size = nanos < 0n ? -nanos : nanos;
  return (nanos < 0n ? "-" : "") + `PT${size / NANOS_PER_SECOND}` + fractionText(size % NANOS_PER_SECOND) + "S";
}

function parseDateText(text) {
  const found = /^([0-9]{4})-([0-9]{2})-([0-9]{2})$/.exec(text);
  if (found === null || found[0].length !== text.length) return null;
  const [year, month, day] = [BigInt(found[1]), BigInt(found[2]), BigInt(found[3])];
  if (!(year >= 1n && year <= 9999n && month >= 1n && month <= 12n && day >= 1n && day <= daysIn(year, month))) return null;
  return daysOf(year, month, day);
}

/** HH:MM:SS, with up to nine digits of a second after a point. No leap second, and no 24:00:00. */
function parseTimeText(text) {
  const found = /^([0-9]{2}):([0-9]{2}):([0-9]{2})(?:\.([0-9]{1,9}))?$/.exec(text);
  if (found === null || found[0].length !== text.length) return null;
  const [hour, minute, second] = [BigInt(found[1]), BigInt(found[2]), BigInt(found[3])];
  if (hour >= 24n || minute >= 60n || second >= 60n) return null;
  return ((hour * 60n + minute) * 60n + second) * NANOS_PER_SECOND + BigInt((found[4] ?? "").padEnd(9, "0"));
}

/** A date, T, a time, and Z or an offset like +01:00, brought to UTC. */
function parseInstantText(text) {
  const days = parseDateText(text.slice(0, 10));
  if (days === null || text.slice(10, 11) !== "T") return null;
  const rest = text.slice(11);
  let clock;
  let offset = 0n;
  if (rest.endsWith("Z")) clock = rest.slice(0, -1);
  else {
    const found = /^([+-])([0-9]{2}):([0-9]{2})$/.exec(rest.slice(-6));
    if (found === null || rest.length < 6 || BigInt(found[2]) >= 24n || BigInt(found[3]) >= 60n) return null;
    clock = rest.slice(0, -6);
    offset = (BigInt(found[2]) * 60n + BigInt(found[3])) * (found[1] === "-" ? -1n : 1n);
  }
  const nanos = parseTimeText(clock);
  if (nanos === null) return null;
  return days * NANOS_PER_DAY + nanos - offset * 60n * NANOS_PER_SECOND;
}

/** PT, then hours, minutes and seconds, each optional but at least one, in that order. Days aren't read. */
function parseDurationText(text) {
  const found = /^(-?)PT(?:([0-9]+)H)?(?:([0-9]+)M)?(?:([0-9]+)(?:\.([0-9]{1,9}))?S)?$/.exec(text);
  if (found === null || found[0].length !== text.length) return null;
  if (found[2] === undefined && found[3] === undefined && found[4] === undefined) return null;
  let nanos = (BigInt(found[2] ?? "0") * 60n + BigInt(found[3] ?? "0")) * 60n * NANOS_PER_SECOND;
  if (found[4] !== undefined) nanos += BigInt(found[4]) * NANOS_PER_SECOND + BigInt((found[5] ?? "").padEnd(9, "0"));
  return found[1] ? -nanos : nanos;
}

function between(number, least, greatest) {
  return typeof number === "bigint" && (least === null || (least <= number && number <= greatest));
}

function compareWhole(a, b) {
  return a < b ? -1 : a > b ? 1 : 0;
}

/** A day of the calendar: days from 1970-01-01, in years 1 to 9999. */
export class PlainDate {
  constructor(days) {
    if (!PlainDate.holds(days)) throw new RangeError("not a PlainDate");
    this.days = days;
    Object.freeze(this);
  }

  static holds(days) {
    return between(days, -719162n, 2932896n);
  }

  /** The day a text writes, as "2026-12-23", or null. */
  static parse(text) {
    const days = parseDateText(text);
    return days !== null && PlainDate.holds(days) ? new PlainDate(days) : null;
  }

  static of(text) {
    const found = typeof text === "string" ? PlainDate.parse(text) : null;
    if (found === null) throw new Refused('expected a Date, as "2026-12-23"');
    return found;
  }

  toString() {
    return dateText(this.days);
  }

  compare(other) {
    return compareWhole(this.days, other.days);
  }
}

/** A time of day: nanoseconds from midnight. */
export class PlainTime {
  constructor(nanos) {
    if (!PlainTime.holds(nanos)) throw new RangeError("not a PlainTime");
    this.nanos = nanos;
    Object.freeze(this);
  }

  static holds(nanos) {
    return between(nanos, 0n, NANOS_PER_DAY - 1n);
  }

  /** The time of day a text writes, as "13:05:00.5", or null. */
  static parse(text) {
    const nanos = parseTimeText(text);
    return nanos !== null && PlainTime.holds(nanos) ? new PlainTime(nanos) : null;
  }

  static of(text) {
    const found = typeof text === "string" ? PlainTime.parse(text) : null;
    if (found === null) throw new Refused('expected a Time, as "13:05:00" or "13:05:00.5"');
    return found;
  }

  toString() {
    return timeText(this.nanos);
  }

  compare(other) {
    return compareWhole(this.nanos, other.nanos);
  }
}

/** A length of time: nanoseconds, of either sign. */
export class Duration {
  constructor(nanos) {
    if (typeof nanos !== "bigint") throw new RangeError("not a Duration");
    this.nanos = nanos;
    Object.freeze(this);
  }

  static holds(nanos) {
    return typeof nanos === "bigint";
  }

  /** The length of time a text writes, as "PT90S", or null. */
  static parse(text) {
    const nanos = parseDurationText(text);
    return nanos !== null ? new Duration(nanos) : null;
  }

  static of(text) {
    const found = typeof text === "string" ? Duration.parse(text) : null;
    if (found === null) throw new Refused('expected a Duration, as "PT90S" or "-PT0.5S"');
    return found;
  }

  toString() {
    return durationText(this.nanos);
  }

  compare(other) {
    return compareWhole(this.nanos, other.nanos);
  }

  add(other) {
    return new Duration(this.nanos + other.nanos);
  }

  sub(other) {
    return new Duration(this.nanos - other.nanos);
  }

  times(count) {
    return new Duration(this.nanos * count);
  }
}

/** A moment: nanoseconds from 1970-01-01T00:00:00Z, on a day in years 1 to 9999. */
export class Instant {
  constructor(nanos) {
    if (!Instant.holds(nanos)) throw new RangeError("not an Instant");
    this.nanos = nanos;
    Object.freeze(this);
  }

  static holds(nanos) {
    return between(nanos, -719162n * NANOS_PER_DAY, 2932897n * NANOS_PER_DAY - 1n);
  }

  /** The instant a text writes, as "2026-12-23T13:05:00Z", or null. */
  static parse(text) {
    const nanos = parseInstantText(text);
    return nanos !== null && Instant.holds(nanos) ? new Instant(nanos) : null;
  }

  static of(text) {
    const found = typeof text === "string" ? Instant.parse(text) : null;
    if (found === null) throw new Refused('expected an Instant, as "2026-12-23T13:05:00Z", in years 1 to 9999');
    return found;
  }

  toString() {
    return instantText(this.nanos);
  }

  compare(other) {
    return compareWhole(this.nanos, other.nanos);
  }

  /** How long after `other` this is. */
  since(other) {
    return new Duration(this.nanos - other.nanos);
  }
}

/** Whether a text is a UUID as the flow language holds one: 8-4-4-4-12 hex digits, in lower case. */
export function isUuid(text) {
  return typeof text === "string" && /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/.test(text) && text.length === 36;
}

/** Whether a text is a URI as the flow language holds one: a scheme, a colon, and no space or control character. */
export function isUri(text) {
  if (typeof text !== "string" || !/^[A-Za-z][A-Za-z0-9+.-]*:/.test(text) || !text.isWellFormed()) return false;
  for (let at = 0; at < text.length; at += 1) {
    const unit = text.charCodeAt(at);
    if (unit <= 0x20 || unit === 0x7f) return false;
  }
  return true;
}

/** Any JSON, held as its compact text, an object's names in order. Two are equal when their texts are. */
export class Json {
  constructor(text) {
    if (typeof text !== "string" || writeJson(parseJson(text)) !== text) throw new RangeError("not compact JSON, which Json.of makes");
    this.text = text;
    Object.freeze(this);
  }

  /** The JSON a text holds, made compact. Text that isn't JSON is refused. */
  static of(text) {
    return new Json(writeJson(parseJson(text)));
  }

  /** The JSON a text holds, or null when it isn't JSON. */
  static parse(text) {
    try {
      return Json.of(text);
    } catch (fault) {
      if (fault instanceof Refused) return null;
      throw fault;
    }
  }

  /** From JSON as `parseJson` gives it. */
  static from(j) {
    return new Json(writeJson(j));
  }

  /** As `parseJson` gives it. */
  tree() {
    return parseJson(this.text);
  }

  toString() {
    return this.text;
  }
}

// Bytes.

const HEX = "0123456789abcdef";
const BASE64 = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/** The bytes as two hex digits each, in lower case. */
export function toHex(bytes) {
  let out = "";
  for (const byte of bytes) out += HEX[byte >> 4] + HEX[byte & 15];
  return out;
}

/** The bytes a text writes as two hex digits each, in either case, or null. */
export function fromHex(text) {
  if (!/^(?:[0-9a-fA-F]{2})*$/.test(text) || /[^0-9a-fA-F]/.test(text)) return null;
  const out = new Uint8Array(text.length / 2);
  for (let at = 0; at < out.length; at += 1) out[at] = parseInt(text.slice(2 * at, 2 * at + 2), 16);
  return out;
}

/** The bytes as Base64, in the standard alphabet with padding. */
export function toBase64(bytes) {
  let out = "";
  for (let at = 0; at < bytes.length; at += 3) {
    const a = bytes[at];
    const b = at + 1 < bytes.length ? bytes[at + 1] : 0;
    const c = at + 2 < bytes.length ? bytes[at + 2] : 0;
    out += BASE64[a >> 2] + BASE64[((a & 3) << 4) | (b >> 4)];
    out += at + 1 < bytes.length ? BASE64[((b & 15) << 2) | (c >> 6)] : "=";
    out += at + 2 < bytes.length ? BASE64[c & 63] : "=";
  }
  return out;
}

/** The bytes a text writes as Base64, or null. Only the one text `toBase64` gives for the bytes is read. */
export function fromBase64(text) {
  if (text.length % 4 !== 0) return null;
  const out = [];
  for (let at = 0; at < text.length; at += 4) {
    const last = at + 4 === text.length;
    const [x, y] = [BASE64.indexOf(text[at]), BASE64.indexOf(text[at + 1])];
    if (x < 0 || y < 0) return null;
    if (last && text[at + 2] === "=" && text[at + 3] === "=") {
      if (y % 16 !== 0) return null;
      out.push(x * 4 + (y >> 4));
      continue;
    }
    const z = BASE64.indexOf(text[at + 2]);
    if (z < 0) return null;
    if (last && text[at + 3] === "=") {
      if (z % 4 !== 0) return null;
      out.push(x * 4 + (y >> 4), (y % 16) * 16 + (z >> 2));
      continue;
    }
    const w = BASE64.indexOf(text[at + 3]);
    if (w < 0) return null;
    out.push(x * 4 + (y >> 4), (y % 16) * 16 + (z >> 2), (z % 4) * 64 + w);
  }
  return Uint8Array.from(out);
}

/** The bytes two hex digits each name, for a literal. */
export function bytesOf(hex) {
  const found = fromHex(hex);
  if (found === null) throw new Refused("expected hex digits, two for each byte");
  return found;
}
