
const JSON_TYPE = "application/json";
const TEXT_TYPE = "text/plain";
const ENCODER = new TextEncoder();

/**
 * A reply, whatever serves it: its status, its content type or null, its bytes or null, and the methods a 405 allows.
 * @typedef {{ status: number, type: string | null, body: Uint8Array | null, allow: string | null }} Reply
 */

/**
 * What a request gives, whatever read it: its two headers as they were sent, its query, and its body's bytes.
 * @typedef {{ contentType: string | null | undefined, accept: string | null | undefined, query: URLSearchParams,
 *   body: () => Promise<Uint8Array> }} Sent
 */

/** The request is refused, with this reply. */
class Turned extends Error {
  constructor(reply) {
    super(String(reply.status));
    this.reply = reply;
  }
}

/** JSON as the runtime writes it: compact, its names in order, each number as it was read. */
function reply(status, j) {
  return { status, type: JSON_TYPE, body: ENCODER.encode($.writeJson(j)), allow: null };
}

/** What is wrong with a request, in the shape the description calls a Problem. */
function problem(status, kind, where, message) {
  return reply(status, new Map([["detail", [new Map([["type", kind], ["loc", where], ["msg", message]])]]]));
}

function notFound() {
  return reply(404, new Map([["detail", "Not Found"]]));
}

function notAllowed(allow) {
  return { ...reply(405, new Map([["detail", "Method Not Allowed"]])), allow };
}

/** Something broke that no request should break. It is said, and nothing of the fault is. */
function broken() {
  return reply(500, new Map([["detail", "Internal Server Error"]]));
}

/** The description the generator wrote, as its own bytes. */
function described(bytes) {
  return { status: 200, type: JSON_TYPE, body: bytes, allow: null };
}

/** A content type without its parameters. */
function kindOf(header) {
  return (header ?? "").split(";")[0].trim().toLowerCase();
}

/**
 * Whether the reply is plain text. The Accept header decides when it names one of text and JSON. When it names
 * neither or both, the reply is in the request's own content type.
 */
function wantsText(accept, kind) {
  const named = new Set((accept ?? "").split(",").map((part) => part.split(";")[0].trim().toLowerCase()));
  const text = named.has(TEXT_TYPE) || named.has("text/*");
  const structured = named.has(JSON_TYPE) || named.has("application/*");
  return text !== structured ? text : kind === TEXT_TYPE;
}

/** The bytes as text. They are UTF-8, and a byte order mark is a character like any other. */
function decoded(bytes) {
  try {
    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
  } catch {
    throw new Turned(problem(422, "string_unicode", ["body"], "the body isn't UTF-8"));
  }
}

/** The most digits a request's whole number may be written with. */
const DIGITS = 4300;

/**
 * Refuses a number written with an exponent of five digits or more, and a whole number written with more than 4,300
 * digits, before anything reads it. They are what Python's API refuses. The library would read either exactly, and a
 * number of a few bytes is then a hundred thousand digits: a small request from anyone could hold the process, and
 * all it serves. A number written with a point or an exponent is kept as it was written, whatever its length.
 */
function bounded(text, where) {
  let quoted = false;
  for (let at = 0; at < text.length; at += 1) {
    const c = text[at];
    if (quoted) {
      if (c === "\\") at += 1;
      else if (c === '"') quoted = false;
    } else if (c === '"') {
      quoted = true;
    } else if (c >= "0" && c <= "9") {
      let end = at;
      while (end < text.length && text[end] >= "0" && text[end] <= "9") end += 1;
      const whole = text[end] !== "." && text[end] !== "e" && text[end] !== "E";
      if (whole && end - at > DIGITS) {
        throw new Turned(problem(422, "json_invalid", where, `it isn't JSON the flow can read: a whole number has more than ${DIGITS} digits, which is too many for a request`));
      }
      // The digits after a point are skipped with it, so that they are never taken for a whole number.
      if (text[end] === ".") {
        end += 1;
        while (end < text.length && text[end] >= "0" && text[end] <= "9") end += 1;
      }
      at = end - 1;
    } else if (c === "e" || c === "E") {
      let end = text[at + 1] === "+" || text[at + 1] === "-" ? at + 2 : at + 1;
      const from = end;
      while (end < text.length && text[end] >= "0" && text[end] <= "9") end += 1;
      if (end - from > 4) {
        throw new Turned(problem(422, "json_invalid", where, "it isn't JSON the flow can read: a number's exponent is too large for a request"));
      }
      at = end - 1;
    }
  }
}

/** Text as JSON, by the runtime's own reader: no number passes through a double. */
function loaded(text, where) {
  bounded(text, where);
  try {
    return $.parseJson(text);
  } catch (fault) {
    if (!(fault instanceof $.Refused)) throw fault;
    throw new Turned(problem(422, "json_invalid", where, `it isn't JSON the flow can read: ${fault.message}`));
  }
}

/** What a query parameter gives its field, as JSON. Given twice, it is its last. */
function queried(query, name, required, asJson) {
  const all = query.getAll(name);
  if (all.length === 0) {
    if (required) throw new Turned(problem(422, "missing", ["query", name], "Field required"));
    return null;
  }
  const value = all[all.length - 1];
  return asJson ? loaded(value, ["query", name]) : value;
}

/** The flow's input as JSON, from a body of JSON, or from a body of plain text and the query. */
async function inputOf(spec, sent) {
  const kind = kindOf(sent.contentType);
  if (kind === JSON_TYPE) return loaded(decoded(await sent.body()), ["body"]);
  if (kind === TEXT_TYPE && spec.content !== null) {
    const text = decoded(await sent.body());
    const j = new Map();
    for (const [name, required, asJson] of spec.query) j.set(name, queried(sent.query, name, required, asJson));
    // One final newline is the sender's, as a shell's echo adds one.
    j.set(spec.content, text.endsWith("\n") ? text.slice(0, -1) : text);
    return j;
  }
  const takes = spec.content !== null ? `${JSON_TYPE} or ${TEXT_TYPE}` : JSON_TYPE;
  throw new Turned(problem(415, "content_type", ["header", "content-type"], `the operation takes ${takes}, and this is ${kind || "not said"}`));
}

/** How the run rested, as a reply. A quiet handoff has nothing to say: it is an acknowledgement. */
function finish(spec, rest, asText, types) {
  if (rest instanceof $.HandedOff && spec.quiet.has(`${rest.flow}/${rest.node}`)) return { status: 204, type: null, body: null, allow: null };
  const j = $.restToJson(types, rest);
  if (rest instanceof $.Ended) {
    if (spec.fails.has(rest.case)) return reply(400, j);
    const field = asText ? spec.plain.get(rest.case) ?? null : null;
    if (field === null) return reply(200, j);
    return { status: 200, type: `${TEXT_TYPE}; charset=utf-8`, body: ENCODER.encode(j.get("value").get(field)), allow: null };
  }
  if (rest instanceof $.HandedOff || rest instanceof $.Waiting) return reply(202, j);
  return reply(501, j);
}

/**
 * Reads the flow's input from what was sent, runs the flow through the library, and replies with how it rested.
 * It knows no framework: each route of this module is this, with its own table.
 * @param {object} spec The operation: its flow, and what the binding says of it.
 * @param {Sent} sent
 * @param {{ inputs: Map<string, any>, endings: Map<string, any>, outputs: Map<string, any>, provided: Map<string, any> }} [types] What reads the input and writes the rest: the package's codec.
 * @returns {Promise<Reply>}
 */
export async function serve(spec, sent, types = codec) {
  let input;
  try {
    input = types.inputs.get(`${spec.flow}/${spec.start}`).read(await inputOf(spec, sent));
  } catch (fault) {
    if (fault instanceof Turned) return fault.reply;
    if (fault instanceof $.Refused) return problem(422, "value_error", ["body"], fault.message);
    throw fault;
  }
  let rest;
  try {
    rest = await spec.run(input);
  } catch (fault) {
    if (fault instanceof $.ContractBroken) return problem(422, "value_error", ["body"], fault.message);
    if (fault instanceof $.NoBody) return problem(501, "not_implemented", [], fault.message);
    throw fault;
  }
  return finish(spec, rest, wantsText(sent.accept, kindOf(sent.contentType)), types);
}

/** The query of a request's address, as it was written. */
function queryOf(address) {
  const at = address.indexOf("?");
  return new URLSearchParams(at < 0 ? "" : address.slice(at + 1));
}
