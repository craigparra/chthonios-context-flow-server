
// The operations of the flow language. Each is total, and means what Lean's evaluator says it means.

/** The value, or `otherwise` when there is none. */
export function orElse(value, otherwise) {
  return value === null ? otherwise : value;
}

/** What a Some holds, or `otherwise` when there is none. */
export function orElseSome(value, otherwise) {
  return value === null ? otherwise : value.value;
}

/** How many code points a text has. */
export function sizeText(text) {
  let count = 0n;
  for (const _ of text) count += 1n;
  return count;
}

/** The pieces between each delimiter, empty ones too. An empty delimiter gives the text whole. */
export function split(text, delimiter) {
  return delimiter === "" ? [text] : text.split(delimiter);
}

/** The texts with the delimiter between each two. */
export function join(parts, delimiter) {
  return parts.join(delimiter);
}

/** The text with a to z as capitals, and nothing else changed. */
export function upper(text) {
  return text.replace(/[a-z]/g, (letter) => String.fromCharCode(letter.charCodeAt(0) - 32));
}

/** The text with A to Z as small letters, and nothing else changed. */
export function lower(text) {
  return text.replace(/[A-Z]/g, (letter) => String.fromCharCode(letter.charCodeAt(0) + 32));
}

/** One run of bytes after another. */
export function concatBytes(a, b) {
  const out = new Uint8Array(a.length + b.length);
  out.set(a, 0);
  out.set(b, a.length);
  return out;
}

/** An index brought into what is there: 0 to `length`. */
function clamp(at, length) {
  return at < 0n ? 0 : at > BigInt(length) ? length : Number(at);
}

/** How many bytes there are. */
export function sizeBytes(bytes) {
  return BigInt(bytes.length);
}

/** How many keys a map has, or how many elements a set has. */
export function sizeOf(held) {
  return BigInt(held.size);
}

/** The text without the spaces, tabs and line ends at its two ends. */
export function trim(text) {
  const blank = (at) => text[at] === " " || text[at] === "\t" || text[at] === "\r" || text[at] === "\n";
  let start = 0;
  let end = text.length;
  while (start < end && blank(start)) start += 1;
  while (end > start && blank(end - 1)) end -= 1;
  return text.slice(start, end);
}

export function containsText(text, part) {
  return text.includes(part);
}

/** Whether the list has an element equal to the item. */
export function containsItem(items, item) {
  return items.some((other) => equal(other, item));
}

export function startsWith(text, part) {
  return text.startsWith(part);
}

export function endsWith(text, part) {
  return text.endsWith(part);
}

/** The text with each `old`, left to right, become `fresh`. An empty `old` changes nothing. */
export function replaceText(text, old, fresh) {
  return old === "" ? text : text.split(old).join(fresh);
}

/** The code points of a text from `start` up to and not `end`, each brought into the text. */
export function sliceText(text, start, end) {
  const points = [...text];
  return points.slice(clamp(start, points.length), clamp(end, points.length)).join("");
}

/** The bytes from `start` up to and not `end`, each brought into what is there. */
export function sliceBytes(bytes, start, end) {
  return bytes.slice(clamp(start, bytes.length), Math.max(clamp(start, bytes.length), clamp(end, bytes.length)));
}

/** Where `part` first starts in the text, counting code points from 0, or null when it is nowhere. */
export function indexOfText(text, part) {
  const at = text.indexOf(part);
  return at < 0 ? null : sizeText(text.slice(0, at));
}

/** Where the item first is in the list, counting from 0, or null when it is nowhere. */
export function indexOfItem(items, item) {
  const at = items.findIndex((other) => equal(other, item));
  return at < 0 ? null : BigInt(at);
}

/** The code points of a text, each as a text. */
export function chars(text) {
  return [...text];
}

/** A value as its own text: a whole number's digits, a decimal's, a date's and the like. */
export function textOf(value) {
  return String(value);
}

export function textOfBool(value) {
  return value ? "true" : "false";
}

/** The compact text of JSON. */
export function textOfJson(j) {
  return j.text;
}

/** The value itself: what is one thing in the flow language under two names. */
export function same(value) {
  return value;
}

/** The whole number the text spells with the digits 0 to 9, after a `-` or none, or null. */
export function parseWhole(text) {
  return /^-?[0-9]+$/.test(text) ? BigInt(text) : null;
}

/** The element at `at`, counting from 0, or null when there is none there. */
export function getItem(items, at) {
  return at >= 0n && at < BigInt(items.length) ? items[Number(at)] : null;
}

export function getItemSome(items, at) {
  return at >= 0n && at < BigInt(items.length) ? new Some(items[Number(at)]) : null;
}

export function first(items) {
  return items.length ? items[0] : null;
}

export function firstSome(items) {
  return items.length ? new Some(items[0]) : null;
}

export function last(items) {
  return items.length ? items[items.length - 1] : null;
}

export function lastSome(items) {
  return items.length ? new Some(items[items.length - 1]) : null;
}

/** The first `count`, `count` being brought into the list. */
export function take(items, count) {
  return items.slice(0, clamp(count, items.length));
}

/** All but the first `count`, `count` being brought into the list. */
export function drop(items, count) {
  return items.slice(clamp(count, items.length));
}

export function reverse(items) {
  return [...items].reverse();
}

/** The list in order: whole numbers as numbers, text by code point, a decimal by its number, a float in the total
 * order of IEEE 754. Equal elements keep their order. */
export function sort(items) {
  return [...items].sort(compare);
}

/** The whole numbers from `start` up to and not `end`. */
export function range(start, end) {
  const out = [];
  for (let at = start; at < end; at += 1n) out.push(at);
  return out;
}

export function sum(numbers) {
  return numbers.reduce((total, number) => total + number, 0n);
}

/** The elements of each list in turn. */
export function flatten(lists) {
  return lists.flat();
}

/** The list without the later copies of an element. */
export function distinct(items) {
  const seen = new Set();
  return items.filter((item) => {
    const key = keyOf(item);
    if (seen.has(key)) return false;
    seen.add(key);
    return true;
  });
}

/** The first of one list with the first of the other, and so on, for as long as both have one. `kind` is the class
 * of a pair. */
export function zip(kind, firsts, seconds) {
  const out = [];
  for (let at = 0; at < firsts.length && at < seconds.length; at += 1) out.push(new kind({ first: firsts[at], second: seconds[at] }));
  return out;
}

/** `a` divided by `b` and rounded down, or null when `b` is 0. */
export function div(a, b) {
  return b === 0n ? null : fdiv(a, b);
}

/** What is left of `a` after `div(a, b)` of `b`, with the sign of `b`, or null when `b` is 0. */
export function mod(a, b) {
  return b === 0n ? null : fmod(a, b);
}

export function abs(a) {
  return a < 0n ? -a : a;
}

export function min(a, b) {
  return a <= b ? a : b;
}

export function max(a, b) {
  return a <= b ? b : a;
}

function sizedOr(number, least, greatest) {
  return least <= number && number <= greatest ? number : null;
}

/** The whole number as an Int8, or null when it is outside the type. The same for each sized integer. */
export function toInt8(number) {
  return sizedOr(number, -128n, 127n);
}

export function toInt16(number) {
  return sizedOr(number, -32768n, 32767n);
}

export function toInt32(number) {
  return sizedOr(number, -2147483648n, 2147483647n);
}

export function toInt64(number) {
  return sizedOr(number, -9223372036854775808n, 9223372036854775807n);
}

export function toUInt8(number) {
  return sizedOr(number, 0n, 255n);
}

export function toUInt16(number) {
  return sizedOr(number, 0n, 65535n);
}

export function toUInt32(number) {
  return sizedOr(number, 0n, 4294967295n);
}

export function toUInt64(number) {
  return sizedOr(number, 0n, 18446744073709551615n);
}

// The calendar.

/** The day that many days on, or null when it is outside years 1 to 9999. */
export function addDays(day, days) {
  return PlainDate.holds(day.days + days) ? new PlainDate(day.days + days) : null;
}

/** How many days after the first day the second is. */
export function daysBetween(a, b) {
  return b.days - a.days;
}

export function yearOf(day) {
  return civil(day.days)[0];
}

/** The month of a day, 1 to 12. */
export function monthOf(day) {
  return civil(day.days)[1];
}

/** The day of the month, 1 to 31. */
export function dayOf(day) {
  return civil(day.days)[2];
}

/** The day of the week, 1 for Monday to 7 for Sunday. */
export function weekdayOf(day) {
  return fmod(day.days + 3n, 7n) + 1n;
}

export function hourOf(time) {
  return time.nanos / 3600000000000n;
}

export function minuteOf(time) {
  return (time.nanos / 60000000000n) % 60n;
}

export function secondOf(time) {
  return (time.nanos / NANOS_PER_SECOND) % 60n;
}

export function nanosecondOf(time) {
  return time.nanos % NANOS_PER_SECOND;
}

/** The day of an instant, at UTC. */
export function dateOf(moment) {
  return new PlainDate(fdiv(moment.nanos, NANOS_PER_DAY));
}

/** The time of day of an instant, at UTC. */
export function timeOf(moment) {
  return new PlainTime(fmod(moment.nanos, NANOS_PER_DAY));
}

/** The instant of a time of a day, at UTC. */
export function instantOf(day, time) {
  return new Instant(day.days * NANOS_PER_DAY + time.nanos);
}

/** The instant that long after, or null when it is outside years 1 to 9999. */
export function addDuration(moment, length) {
  const nanos = moment.nanos + length.nanos;
  return Instant.holds(nanos) ? new Instant(nanos) : null;
}

export function seconds(number) {
  return new Duration(number * NANOS_PER_SECOND);
}

export function nanoseconds(number) {
  return new Duration(number);
}

/** The whole seconds of a length of time, rounded down. */
export function toSeconds(length) {
  return fdiv(length.nanos, NANOS_PER_SECOND);
}

export function toNanoseconds(length) {
  return length.nanos;
}

export function parseDate(text) {
  return PlainDate.parse(text);
}

export function parseTime(text) {
  return PlainTime.parse(text);
}

export function parseInstant(text) {
  return Instant.parse(text);
}

export function parseDuration(text) {
  return Duration.parse(text);
}

/** The UUID a text writes in either case, in lower case, or null. */
export function parseUuid(text) {
  const lowered = lower(text);
  return isUuid(lowered) ? lowered : null;
}

/** The text, when it is a URI, or null. */
export function parseUri(text) {
  return isUri(text) ? text : null;
}

// Maps and sets. Each is kept in the order of its keys, and a key is found by its value.

function placeOf(keys, key) {
  let at = 0;
  while (at < keys.length && compare(keys[at], key) < 0) at += 1;
  return at;
}

/** The value of a key, or null when the map has no such key. */
export function lookup(entries, key) {
  for (const [other, value] of entries) if (equal(other, key)) return value;
  return null;
}

export function lookupSome(entries, key) {
  for (const [other, value] of entries) if (equal(other, key)) return new Some(value);
  return null;
}

export function hasKey(entries, key) {
  for (const other of entries.keys()) if (equal(other, key)) return true;
  return false;
}

/** The map with the key at the value, in place of any value it had. */
export function put(entries, key, value) {
  const pairs = [...entries].filter(([other]) => !equal(other, key));
  pairs.splice(placeOf(pairs.map((pair) => pair[0]), key), 0, [key, value]);
  return new Map(pairs);
}

/** The map without the key. */
export function removeKey(entries, key) {
  return new Map([...entries].filter(([other]) => !equal(other, key)));
}

/** The map's keys, in order. */
export function keys(entries) {
  return [...entries.keys()];
}

/** The map's values, in the order of their keys. */
export function values(entries) {
  return [...entries.values()];
}

/** The map's entries, in the order of their keys. `kind` is the class of an entry. */
export function entries(kind, held) {
  return [...held].map(([key, value]) => new kind({ key, value }));
}

/** The map of a list of entries. A key that comes twice has its last value. */
export function toMap(items) {
  // The sort keeps entries with one key in the order they came, so the last of each is the one to keep.
  const sorted = [...items].sort((x, y) => compare(x.key, y.key));
  return new Map(sorted.filter((item, at) => at + 1 === sorted.length || !equal(item.key, sorted[at + 1].key)).map((item) => [item.key, item.value]));
}

export function has(items, item) {
  for (const other of items) if (equal(other, item)) return true;
  return false;
}

/** The set with the item in it. */
export function add(items, item) {
  if (has(items, item)) return items;
  const all = [...items];
  all.splice(placeOf(all, item), 0, item);
  return new Set(all);
}

/** The set without the item. */
export function removeItem(items, item) {
  return new Set([...items].filter((other) => !equal(other, item)));
}

/** The elements in order, each once. */
function inOrderOnce(items) {
  const sorted = [...items].sort(compare);
  return new Set(sorted.filter((item, at) => at === 0 || !equal(item, sorted[at - 1])));
}

export function union(a, b) {
  return inOrderOnce([...a, ...b]);
}

export function intersect(a, b) {
  const others = new Set([...b].map(keyOf));
  return new Set([...a].filter((item) => others.has(keyOf(item))));
}

/** The set's elements, in order. */
export function toList(items) {
  return [...items];
}

/** The set of a list's elements. */
export function toSet(items) {
  return inOrderOnce(items);
}

// JSON.

/** The value of an object's name, or null when the JSON isn't an object or has no such name. */
export function jsonGet(j, name) {
  const held = j.tree();
  return held instanceof Map && held.has(name) ? Json.from(held.get(name)) : null;
}

/** The element of an array at `at`, counting from 0, or null when the JSON isn't an array or is too short. */
export function jsonAt(j, at) {
  const held = j.tree();
  return Array.isArray(held) && at >= 0n && at < BigInt(held.length) ? Json.from(held[Number(at)]) : null;
}

/** The text, when the JSON is a string, or null. */
export function asText(j) {
  const held = j.tree();
  return typeof held === "string" ? held : null;
}

/** The whole number, when the JSON is a number that is whole however it is written, or null. */
export function asInt(j) {
  const held = j.tree();
  return held instanceof Num ? held.whole() : null;
}

export function asBool(j) {
  const held = j.tree();
  return typeof held === "boolean" ? held : null;
}

/** The elements, when the JSON is an array, or null. */
export function asList(j) {
  const held = j.tree();
  return Array.isArray(held) ? held.map((item) => Json.from(item)) : null;
}

/** The JSON a text holds, or null when it isn't JSON. */
export function jsonOfText(text) {
  return Json.parse(text);
}

// Decimals.

/** `num / den` as a whole number, rounded as the mode says. `den` isn't 0. Down is toward zero and Up away from it.
 * HalfUp sends a tie away from zero, and HalfEven to the even one. `modes` gives the class of each way to round. */
function roundDiv(modes, num, den, mode) {
  if (den < 0n) [num, den] = [-num, -den];
  const q = fdiv(num, den);
  const r = num - q * den;
  if (r === 0n) return q;
  const name = Object.keys(modes).find((each) => mode instanceof modes[each]);
  if (name === "Floor") return q;
  if (name === "Ceiling") return q + 1n;
  if (name === "Down") return num < 0n ? q + 1n : q;
  if (name === "Up") return num < 0n ? q : q + 1n;
  if (2n * r !== den) return 2n * r < den ? q : q + 1n;
  if (name === "HalfUp") return num < 0n ? q : q + 1n;
  if (name === "HalfEven") return q % 2n === 0n ? q : q + 1n;
  throw new TypeError("not a way to round");
}

/** The decimal at `scale` places, rounded as the mode says. A scale below 0 is 0, and a larger scale adds zeros. */
export function roundDecimal(modes, value, scale, mode) {
  const places = scale < 0n ? 0n : scale;
  if (value.scale <= places) return new Decimal(value.unscaled * 10n ** (places - value.scale), places);
  return new Decimal(roundDiv(modes, value.unscaled, 10n ** (value.scale - places), mode), places);
}

/** `a / b` at `scale` places, rounded as the mode says, or null when `b` is zero. A scale below 0 is 0. */
export function divide(modes, a, b, scale, mode) {
  if (b.unscaled === 0n) return null;
  const places = scale < 0n ? 0n : scale;
  return new Decimal(roundDiv(modes, a.unscaled * 10n ** (b.scale + places), b.unscaled * 10n ** a.scale, mode), places);
}

/** The whole number as a decimal with no places. */
export function toDecimal(number) {
  return new Decimal(number, 0n);
}

export function parseDecimal(text) {
  return Decimal.parse(text);
}

/** How many places a decimal has. */
export function scaleOf(value) {
  return value.scale;
}
