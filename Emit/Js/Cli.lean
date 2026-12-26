import Emit.Command
import Emit.Js.Run
import Emit.Js.Runtime
/-!
A flow as a command line.

The library works with JavaScript's values and knows no content type. `src/cli.js` is the layer that does: it turns
arguments and standard input into a flow's input, runs the flow through the library, and turns how the run rested
into text and an exit code. What the graph can't say, the binding does: which field plain text fills, which field of
an ending is given as plain text, which endings mean failure, and which handoffs are a quiet success.

The module goes through `codec` alone, as JSON, so it names none of the package's types. It is the only module that
imports from Node: `parseArgs` to read the arguments, the process for its streams, and the file system for `--input`.
What reads the arguments and writes the result is one fixed text, `runtime/cli.js`, and each command is a table for it.
-/
namespace Emit.Js
open Flow
open Lean (Json)

/-- The names `src/cli.js` has at its top, which a command's function can't take. -/
def cliNames : List String :=
  ["readFileSync", "process", "parseArgs", "codec", "ENCODER", "NEGATIVE", "Wrong", "standardIo", "textOf", "jsonOf", "shown", "usage",
   "help", "argumentsOf", "inputOf", "command", "main"]

/-- A command's function in `src/cli.js`, for each command's name. -/
def cliFunctions (names : List String) : List String :=
  distinct (names.map (fun n => safe (lowerCamel n))) (cliNames ++ jsKeywords ++ globalNames)

/-- The binding's commands, each with its function in `src/cli.js`. -/
def checkCommands (b : Binding) (flows emitted : List Flow) : Except String (List Command) :=
  Emit.checkCommands cliFunctions b flows emitted

/-- The file of a layer's module, without `.js`: `wanted`, or that with a number where a flow's module has it. -/
def layerStem (emitted : List Flow) (wanted : String) : String :=
  (distinct [wanted] (emitted.map (flowStem emitted) ++ ["index", "runtime", "types", "codec", "provided", "bodies"])).headD wanted

def cliStem (emitted : List Flow) : String := layerStem emitted "cli"

/-- The name a layer knows a flow's module by, which no name of its own can be. -/
def layerFlow (emitted : List Flow) (f : Flow) : String := flowJs emitted f ++ "_"

def kindWord (k : SwitchKind) : String :=
  match k with
  | .text => "text"
  | .flag => "flag"
  | .json => "json"

def jsBool (b : Bool) : String := if b then "true" else "false"

/-- A set of texts, in order, so that the order they were written in changes no byte. -/
def jsSet (xs : List String) : String := "new Set([" ++ ", ".intercalate ((sortedNames xs).map jsString) ++ "])"

/-- A handoff as a quiet one is told: its flow, a slash and its node. Neither name holds a slash. -/
def quietKey (q : String × String) : String := s!"{q.1}/{q.2}"

/-- One command's function: the table of what it reads and writes, given to `command`. -/
def commandFunction (emitted : List Flow) (c : Command) : List String :=
  let o := c.operation
  let switches := c.switches.map (fun (field, t) =>
    "{ field: " ++ jsString field ++ ", name: " ++ jsString ((switchName field).drop 2).toString ++ ", kind: \"" ++ kindWord (switchKind t)
      ++ "\", required: " ++ jsBool t.optOf?.isNone ++ " },")
  ["/**",
   s!" * The command {commentText c.name}: runs {commentText c.flow.name}, and gives the exit code.",
   " *",
   " * 0: the run ended, or handed off quietly. 1: it ended at an ending that means failure. 2: the arguments are wrong.",
   " * 3: the input isn't the flow's. 4: the run rests without ending, and the rest is written as JSON. 5: a node has",
   " * no body yet. 141: whoever was reading the result stopped reading.",
   " * @param {string[]} [argv] The arguments, without the program's own name.",
   " * @param {Io} [io] Where standard input is read, and where the result and a fault are written.",
   " * @returns {Promise<number>}",
   " */",
   s!"export function {c.function}(argv = process.argv.slice(2), io = standardIo()) " ++ "{",
   "  return command({",
   s!"    name: {jsString c.name},",
   s!"    flow: {jsString c.flow.name},",
   s!"    start: {jsString c.start.name},",
   s!"    run: {layerFlow emitted c.flow}.run,",
   s!"    record: {jsBool c.isRecord},",
   s!"    content: {(o.content.map jsString).getD "null"},"]
  ++ (if switches.isEmpty then ["    switches: [],"] else ["    switches: ["] ++ switches.map ("      " ++ ·) ++ ["    ],"])
  ++ [s!"    plain: new Map([{", ".intercalate (o.plain.map (fun (k, v) => s!"[{jsString k}, {jsString v}]"))}]),",
      s!"    fails: {jsSet o.fails},",
      s!"    quiet: {jsSet (c.quiet.map quietKey)},",
      "  }, argv, io);",
      "}"]

/-- `src/cli.js`, without its header: what reads the arguments, and a function for each command. -/
def cliModule (b : Binding) (emitted : List Flow) (cs : List Command) : String :=
  let modules := (emitted.filter (fun f => cs.any (·.flow.name == f.name))).map (fun f =>
    s!"import * as {layerFlow emitted f} from \"./{flowStem emitted f}.js\";")
  let head := [s!"// The command lines of {commentText b.package}, as its binding gives them. Only this module knows of arguments, streams and",
    "// exit codes. Each command reads its input, runs its flow through the library, and writes how the run rested.",
    "import { readFileSync } from \"node:fs\";", "import process from \"node:process\";", "import { parseArgs } from \"node:util\";", "",
    "import * as codec from \"./codec.js\";", "import * as $ from \"./runtime.js\";"] ++ modules
  "\n".intercalate head ++ "\n" ++ cliHelpers
    ++ String.join (cs.map (fun c => "\n" ++ "\n".intercalate (commandFunction emitted c) ++ "\n"))

/-- `bin/<command>.js`, without its header: what the package installs as the command. -/
def cliLauncher (emitted : List Flow) (c : Command) (digest : String) : String :=
  "#!/usr/bin/env node\n" ++ headerLine digest ++ "\n"
    ++ s!"// The command {commentText c.name}, as the process: its arguments, its streams and its exit code.\n"
    ++ "import { " ++ ", ".intercalate (sortedNames [c.function, "main"]) ++ " } from \"../src/" ++ cliStem emitted ++ ".js\";\n\n"
    ++ s!"await main({c.function});\n"

/-- What `package.json` gains for the commands: each as a `bin`. -/
def cliProject (cs : List Command) : List (String × Json) :=
  if cs.isEmpty then [] else [("bin", Json.mkObj (cs.map (fun c => (c.name, Json.str s!"./bin/{c.name}.js"))))]

/-- `test/cli.test.js`, without its header: each command, held to its cases. The test compares, and decides nothing. -/
def cliTestModule (emitted : List Flow) (cs : List Command) : String :=
  let head := ["// Each command, held to the cases Lean derived from its flow's run fixtures, and to what it can't take.",
    "import assert from \"node:assert/strict\";", "import { spawn, spawnSync } from \"node:child_process\";",
    "import { once } from \"node:events\";",
    "import { mkdtempSync, readFileSync, rmSync, writeFileSync } from \"node:fs\";", "import { tmpdir } from \"node:os\";",
    "import { join } from \"node:path\";", "import process from \"node:process\";", "import test from \"node:test\";",
    "import { fileURLToPath } from \"node:url\";", "",
    s!"import * as cli from \"../src/{cliStem emitted}.js\";", "import * as codec from \"../src/codec.js\";", "import * as $ from \"../src/runtime.js\";"]
    ++ (emitted.filter (fun f => cs.any (·.flow.name == f.name))).map (fun f =>
      s!"import * as {layerFlow emitted f} from \"../src/{flowStem emitted f}.js\";")
  let calls := cs.map (fun c =>
    let switches := c.switches.map (fun (field, t) =>
      s!"[{jsString field}, {jsString ((switchName field).drop 2).toString}, \"{kindWord (switchKind t)}\", {jsBool t.optOf?.isNone}]")
    s!"command({jsString c.name}, cli.{c.function}, " ++ "{ " ++ s!"flow: {jsString c.flow.name}, start: {jsString c.start.name}, run: {layerFlow emitted c.flow}.run, "
      ++ "content: " ++ jsBool c.operation.content.isSome
      ++ ", switches: [" ++ ", ".intercalate switches ++ "] });")
  "\n".intercalate head ++ "\n" ++ cliTestHelpers ++ "\n" ++ "\n".intercalate calls ++ "\n"

end Emit.Js
