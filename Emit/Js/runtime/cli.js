
/**
 * Where a command reads and writes. `stdin` gives the whole of standard input as bytes, and is asked only when the
 * command needs it. `stdout` and `stderr` each take bytes, and may give a promise.
 * @typedef {{ stdin: () => Uint8Array | Promise<Uint8Array>, stdout: (bytes: Uint8Array) => unknown, stderr: (bytes: Uint8Array) => unknown }} Io
 */

/**
 * A command, as its binding and its flow give it.
 * @typedef {object} Spec
 * @property {string} name The command's name.
 * @property {string} flow The flow it runs.
 * @property {string} start The flow's start node, whose input the command reads.
 * @property {(input: any) => Promise<$.Rest>} run The flow's run.
 * @property {boolean} record Whether the input is a record, and so has fields.
 * @property {string | null} content The field plain text fills, or null.
 * @property {{ field: string, name: string, kind: "text" | "flag" | "json", required: boolean }[]} switches A switch for each other field.
 * @property {Map<string, string>} plain By the case of an ending: the field written as plain text.
 * @property {Set<string>} fails The endings that mean failure.
 * @property {Set<string>} quiet The handoffs that are a quiet success, each as its flow, a slash and its node.
 */

const ENCODER = new TextEncoder();

/** A number below zero, as an argument: in any script's digits, and with a newline at its end or without. */
const NEGATIVE = /^-\p{Nd}+\n?$|^-\p{Nd}*\.\p{Nd}+\n?$/u;

/** The arguments end the command here: they are wrong, and this says how. */
class Wrong extends Error {}

/**
 * The process's own streams. Standard input is read whole, as bytes, and only when it is asked for.
 * @returns {Io}
 */
export function standardIo() {
  const write = (stream) => (bytes) => new Promise((done, failed) => {
    stream.write(bytes, (fault) => (fault ? failed(fault) : done()));
  });
  return {
    stdin: async () => {
      const parts = [];
      let size = 0;
      for await (const part of process.stdin) {
        parts.push(part);
        size += part.length;
      }
      const all = new Uint8Array(size);
      let at = 0;
      for (const part of parts) {
        all.set(part, at);
        at += part.length;
      }
      return all;
    },
    stdout: write(process.stdout),
    stderr: write(process.stderr),
  };
}

/** The bytes as text. They are UTF-8, whatever the locale says, and what isn't is refused. */
function textOf(bytes, what) {
  try {
    return new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes);
  } catch {
    throw new $.Refused(`${what} isn't UTF-8`);
  }
}

function jsonOf(text, what) {
  try {
    return $.parseJson(text);
  } catch (fault) {
    if (!(fault instanceof $.Refused)) throw fault;
    throw new $.Refused(`${what} isn't JSON the flow can read: ${fault.message}`);
  }
}

/** How a switch is written in the usage line and in the help. */
function shown(each) {
  if (each.kind === "flag") return `--${each.name} | --no-${each.name}`;
  return `--${each.name} ${each.kind === "text" ? "TEXT" : "JSON"}`;
}

/** The line that says how the command is called. */
function usage(spec) {
  const parts = ["[--help]", "[--json]", "[--input FILE]", ...spec.switches.map((each) => `[${shown(each)}]`)];
  if (spec.content !== null) parts.push("[TEXT ...]");
  return `usage: ${spec.name} ${parts.join(" ")}`;
}

/** What `--help` writes. */
function help(spec) {
  const rows = [];
  if (spec.content !== null) rows.push(["TEXT", `the input's ${spec.content}. Without it, standard input is read.`]);
  rows.push(["--help, -h", "show this help and exit"]);
  rows.push(["--json", "read the whole input as JSON, from standard input or --input, and write the result as JSON"]);
  rows.push(["--input FILE", "read the whole input as JSON from FILE"]);
  for (const each of spec.switches) {
    rows.push([shown(each), `the input's ${each.field}${each.kind === "json" ? ", as JSON" : ""}.${each.required ? "" : " It needn't be given."}`]);
  }
  const width = Math.max(...rows.map((row) => row[0].length));
  return `${usage(spec)}\n\nRuns the flow ${spec.flow}.\n\n${rows.map((row) => `  ${row[0].padEnd(width)}  ${row[1]}`).join("\n")}\n`;
}

/** The arguments, read with `parseArgs`: what each switch was given, and what follows the switches. */
function argumentsOf(spec, argv) {
  const options = { __proto__: null, help: { type: "boolean", short: "h" }, json: { type: "boolean" }, input: { type: "string" } };
  for (const each of spec.switches) {
    if (each.kind === "flag") {
      options[each.name] = { type: "boolean" };
      options[`no-${each.name}`] = { type: "boolean" };
    } else options[each.name] = { type: "string" };
  }
  // An argument that starts with - and is a value all the same: a number below zero, or text with a space in it.
  // parseArgs would take it for a switch, so each stands aside while the arguments are read, and comes back after.
  const known = new Set(["-h", ...Object.keys(options).map((name) => `--${name}`)]);
  const aside = [];
  // What stands in for one is text no argument holds, so nothing that was given is ever taken for it.
  let mark = "\u0000";
  while (argv.some((arg) => arg.includes(mark))) mark += "\u0000";
  const args = argv.map((arg) => {
    if (arg[0] !== "-") return arg;
    if (arg.includes("=") && known.has(arg.slice(0, arg.indexOf("=")))) return arg;
    if (!NEGATIVE.test(arg) && !arg.includes(" ")) return arg;
    aside.push(arg);
    return `${mark}${aside.length - 1}`;
  });
  const back = (value) => (typeof value === "string" && value.startsWith(mark) ? aside[Number(value.slice(mark.length))] : value);
  // What parseArgs says of the arguments, with each that stood aside back in its place.
  const wrong = (fault) => {
    if (typeof fault?.code !== "string" || !fault.code.startsWith("ERR_PARSE_ARGS_")) throw fault;
    let said = fault.message;
    for (let at = aside.length - 1; at >= 0; at -= 1) said = said.replaceAll(`${mark}${at}`, () => aside[at]);
    return new Wrong(said);
  };
  // --help or -h asks for the help wherever a switch may stand: not after --, and not where a switch's value does.
  // A switch before it that is given wrongly is said first, and one that isn't known is not.
  const loose = parseArgs({ args, options, strict: false, allowPositionals: true, tokens: true });
  const asked = loose.tokens.find((token) => token.kind === "option" && token.name === "help" && token.value === undefined);
  if (asked !== undefined) {
    try {
      parseArgs({ args: args.slice(0, asked.index), options, strict: true, allowPositionals: true });
    } catch (fault) {
      if (fault?.code === "ERR_PARSE_ARGS_INVALID_OPTION_VALUE") throw wrong(fault);
    }
    return { help: true };
  }
  let read;
  try {
    read = parseArgs({ args, options, strict: true, allowPositionals: spec.content !== null, tokens: true });
  } catch (fault) {
    throw wrong(fault);
  }
  // A switch has its whole name and two dashes. parseArgs would take -n for --n, where the command has one.
  for (const token of read.tokens) {
    if (token.kind === "option" && !token.rawName.startsWith("--")) throw new Wrong(`unrecognized arguments: ${token.rawName}`);
  }
  // A switch and its opposite: the last one given says which.
  const flags = new Map();
  // What follows the switches is one run of arguments: one that comes after a later switch belongs to nothing.
  let ended = false;
  let words = false;
  for (const token of read.tokens) {
    if (token.kind === "option") {
      if (words) ended = true;
      const off = token.name.startsWith("no-") ? token.name.slice(3) : null;
      if (spec.switches.some((each) => each.kind === "flag" && each.name === token.name)) flags.set(token.name, true);
      else if (off !== null && spec.switches.some((each) => each.kind === "flag" && each.name === off)) flags.set(off, false);
    } else if (token.kind === "option-terminator") ended = false;
    else if (token.kind === "positional") {
      if (ended) throw new Wrong(`unrecognized arguments: ${back(token.value)}`);
      words = true;
    }
  }
  const switches = new Map();
  for (const each of spec.switches) {
    const value = each.kind === "flag" ? flags.get(each.name) : back(read.values[each.name]);
    if (value !== undefined) switches.set(each.name, value);
  }
  return { help: false, json: read.values.json === true, input: back(read.values.input), switches, words: read.positionals.map(back) };
}

/** The flow's input as JSON, from the arguments and from standard input. */
async function inputOf(spec, args, io) {
  const whole = async () => {
    let bytes;
    if (args.input === undefined) bytes = await io.stdin();
    else {
      try {
        bytes = readFileSync(args.input);
      } catch (fault) {
        throw new Wrong(`--input: ${fault.message}`);
      }
    }
    return jsonOf(textOf(bytes, "the input"), "the input");
  };
  if (!spec.record) return whole();
  const asWhole = args.json || args.input !== undefined;
  if (asWhole && (args.words.length > 0 || args.switches.size > 0)) {
    throw new Wrong("--json and --input take the whole input as JSON: leave out the other arguments");
  }
  // With no content field, the switches build the input, and with none given it is read as JSON.
  if (asWhole || (spec.content === null && args.switches.size === 0)) return whole();
  const j = new Map();
  for (const each of spec.switches) {
    const value = args.switches.get(each.name);
    if (value === undefined) {
      if (each.required) throw new Wrong(`--${each.name} is needed`);
      j.set(each.field, null);
    } else j.set(each.field, each.kind === "json" ? jsonOf(value, `--${each.name}`) : value);
  }
  if (spec.content !== null) {
    if (args.words.length > 0) j.set(spec.content, args.words.join(" "));
    else {
      // One final newline is the sender's, as a shell's echo adds one.
      const text = textOf(await io.stdin(), "standard input");
      j.set(spec.content, text.endsWith("\n") ? text.slice(0, -1) : text);
    }
  }
  return j;
}

/**
 * Runs a command: reads its input, runs its flow through the library, writes how the run rested, and gives the
 * exit code. A quiet handoff writes nothing: it is an acknowledgement. Each of this module's commands is this, with
 * its own table.
 * @param {Spec} spec
 * @param {string[]} argv
 * @param {Io} io
 * @param {{ inputs: Map<string, any>, endings: Map<string, any>, outputs: Map<string, any>, provided: Map<string, any> }} [types] What reads the input and writes the rest: the package's codec.
 * @returns {Promise<number>}
 */
export async function command(spec, argv, io, types = codec) {
  const say = async (code, text) => {
    await io.stderr(ENCODER.encode(text));
    return code;
  };
  const put = async (code, text) => {
    try {
      await io.stdout(ENCODER.encode(text));
    } catch (fault) {
      // Whoever was reading has stopped.
      if (fault?.code === "EPIPE") return 141;
      throw fault;
    }
    return code;
  };
  let args;
  let input;
  try {
    args = argumentsOf(spec, argv);
    if (args.help) return put(0, help(spec));
    for (const argument of argv) {
      if (!argument.isWellFormed()) throw new $.Refused("an argument isn't text that UTF-8 can write");
    }
    input = types.inputs.get(`${spec.flow}/${spec.start}`).read(await inputOf(spec, args, io));
  } catch (fault) {
    if (fault instanceof Wrong) return say(2, `${usage(spec)}\n${spec.name}: error: ${fault.message}\n`);
    if (fault instanceof $.Refused) return say(3, `${spec.name}: ${fault.message}\n`);
    throw fault;
  }
  let rest;
  try {
    rest = await spec.run(input);
  } catch (fault) {
    if (fault instanceof $.ContractBroken) return say(3, `${spec.name}: ${fault.message}\n`);
    if (fault instanceof $.NoBody) return say(5, `${spec.name}: ${fault.message}\n`);
    throw fault;
  }
  if (rest instanceof $.HandedOff && spec.quiet.has(`${rest.flow}/${rest.node}`)) return 0;
  let code = 4;
  let field = null;
  if (rest instanceof $.Ended) {
    code = spec.fails.has(rest.case) ? 1 : 0;
    field = args.json ? null : spec.plain.get(rest.case) ?? null;
  }
  const j = $.restToJson(types, rest);
  return put(code, `${field === null ? $.writeJson(j) : j.get("value").get(field)}\n`);
}

/**
 * Runs a command as the process: with the process's arguments and streams, and its exit code as the process's.
 * @param {(argv?: string[], io?: Io) => Promise<number>} entry One of this module's commands.
 * @returns {Promise<void>}
 */
export async function main(entry) {
  // A reader that stops reading is said once, by the exit code, and never as a fault of the process.
  process.stdout.on("error", (fault) => {
    if (fault?.code !== "EPIPE") throw fault;
    process.exit(141);
  });
  process.exitCode = await entry(process.argv.slice(2), standardIo());
}
