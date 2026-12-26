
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
