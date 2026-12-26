import Tests.JsEmit
import Tests.JsVocabulary
import Tests.Cli
open Tests Flow

/-! A flow as a command in JavaScript: the module `flow emit` writes for a binding's command, its launcher, and the
cases its tests are given, which are the ones every language is given. -/
namespace Tests.JsCli
open Tests.Emit (has readFile)
open Tests.Review (flowsOf)
open Tests.JsEmit (contentOf importsOf codeOf lstrip)
open Tests.JsVocabulary (js term)
open Tests.Cli (op names command echoOp)
open Lean (Json)

def api (title : String) (ops : List Json) : Json := Json.mkObj [("kind", .str "api"), ("name", .str title), ("operations", .arr ops.toArray)]

/-- A JavaScript profile, with the directions given for its command and its API. -/
def profile (fields : List (String × Json)) : Json :=
  Json.mkObj ([("name", .str "javascript-interfaces"), ("language", js "node-22" "language"),
    ("component", term "flow-bind:library" "component" "determined")] ++ fields)

def withCommand : List (String × Json) := [("command", js "parse-args" "command")]

/-- The JavaScript package of `flow` in `path`, bound with the interfaces given. -/
def emit (path flow package : String) (interfaces : List Json) (prof : List (String × Json) := withCommand) :
    IO (Except String (List Emit.File)) := do
  let flows ← flowsOf path
  let file ← readFile path
  pure (do
    let b ← Emit.Binding.read "x.json" (some (Json.mkObj ([("binding", .str "b"), ("flow", .str flow), ("package", .str package),
      ("profile", profile prof)] ++ (if interfaces.isEmpty then [] else [("interfaces", .arr interfaces.toArray)]))))
    Emit.package file flows flow b "sound")

def echo (o : Json := echoOp) : IO (Except String (List Emit.File)) :=
  emit "examples/fading-echo.json" "echo-text" "fading-echo" [command "fading-echo" o]
def fields (name : String) (o : Json) : IO (Except String (List Emit.File)) :=
  emit "Tests/data/cli-fields.json" name "fields-pkg" [command "fields" o]

/-- A flow named as the command's own module, and one named as the API's. -/
def named (name : String) : String :=
  "{\"flows\":[{\"name\":\"" ++ name ++ "\",\"start\":\"go\",\"nodes\":[{\"name\":\"go\",\"kind\":\"function\","
  ++ "\"in\":\"{ n: Int }\",\"out\":\"| Done { n: Int }\",\"ends\":[\"Done\"],\"transform\":\"Done({ n: in.n })\"}]}]}"

def emitNamed (flow package : String) (interfaces : List Json) (prof : List (String × Json)) : Except String (List Emit.File) := do
  let source := named flow
  let flows ← Tests.Emit.loaded source
  let b ← Emit.Binding.read "x.json" (some (Json.mkObj [("binding", .str "b"), ("flow", .str flow), ("package", .str package),
    ("profile", profile prof), ("interfaces", .arr interfaces.toArray)]))
  Emit.package (Tests.Command.parse source) flows flow b "open"

/-- The name a line starts with: its letters, digits, `_` and `$`. -/
def firstName (l : String) : Option String :=
  let name := String.ofList (l.toList.takeWhile (fun c => c.isAlphanum || c == '_' || c == '$'))
  if name.isEmpty then none else some name

/-- The names a module has at its top: what it imports, and each function, constant and class it declares. -/
def topNames (text : String) : List String :=
  (text.splitOn "\n").flatMap (fun l =>
    let after := fun (lead : String) => if l.startsWith lead then firstName (l.drop lead.length).toString else none
    if l.startsWith "import * as " then (after "import * as ").toList
    else if l.startsWith "import { " then
      ((((l.drop "import { ".length).toString.splitOn " }").headD "").splitOn ", ").filterMap (fun n => firstName ((n.splitOn " as ").getLast?.getD n))
    else if l.startsWith "import " then (after "import ").toList
    else (["export async function ", "export function ", "async function ", "function ", "export const ", "const ", "let ", "class "].filterMap after).take 1)

/-- What a layer may import from Node, by its file. -/
def nodeImports (path : String) : List String :=
  if path == "src/cli.js" then ["node:fs", "node:process", "node:util"] else []

def run : IO Unit := do
  let plainFiles := (← emit "examples/fading-echo.json" "echo-text" "fading-echo" [] []).toOption.getD []
  let directed := (← emit "examples/fading-echo.json" "echo-text" "fading-echo" []).toOption.getD []
  let files := (← echo).toOption.getD []
  let cli := contentOf files "src/cli.js"
  check "a binding with a command gives src/cli.js" (!cli.isEmpty)
  check "and one with none gives none" (!plainFiles.isEmpty && !plainFiles.any (fun f => has f.path "cli" || f.path.startsWith "bin/"))
  check "a profile with the command's direction and no command gives the files of one without"
    (!directed.isEmpty && directed.map (·.path) == plainFiles.map (·.path)
      && directed.all (fun f => ["flow-manifest.json", "flow-directions.json"].contains f.path || (plainFiles.find? (·.path == f.path)).map (·.content) == some f.content))
  check "the library's files are the same bytes with a command as without"
    (plainFiles.all (fun f => ["package.json", "flow-manifest.json", "flow-directions.json"].contains f.path
      || (files.find? (·.path == f.path)).map (·.content) == some f.content))
  expectEq "a command adds its launcher, its module, its cases and its tests, and nothing else"
    ((files.map (·.path)).filter (fun p => !plainFiles.any (·.path == p)))
    ["bin/fading-echo.js", "src/cli.js", "test/cli.test.js", "test/fixtures/cli/fading-echo.json"]
  for part in ["export function fadingEcho(argv = process.argv.slice(2), io = standardIo())", "import { parseArgs } from \"node:util\";",
      "strict: true", "name: \"fading-echo\"", "flow: \"echo-text\"", "start: \"split-text\"", "run: echoText_.run", "content: \"text\"",
      "new Map([[\"Spoken\", \"text\"]])", "new Set([\"echo-words/silent\"])", "export async function main("] do
    check s!"the echo's command holds {part}" (has cli part)
  check "the content field is no switch" (!has cli "field: \"text\"")
  -- Each switch is named and typed as the neutral module says.
  let echoFlows ← flowsOf "examples/fading-echo.json"
  let kindWord := fun (k : Emit.SwitchKind) => match k with
    | .text => "text"
    | .flag => "flag"
    | .json => "json"
  let switchLine := fun (field : String) (t : Ty) =>
    "{ field: " ++ Emit.Js.jsString field ++ ", name: " ++ Emit.Js.jsString ((Emit.switchName field).drop 2).toString
      ++ ", kind: \"" ++ kindWord (Emit.switchKind t) ++ "\", required: " ++ (if t.optOf?.isNone then "true" else "false") ++ " }"
  let inputOf := fun (flows : List Flow) (name : String) => match (Tests.Emit.nodeIn (Tests.Emit.flowIn flows name) (Tests.Emit.flowIn flows name).start).inTy with
    | .record fs => fs.toList
    | _ => []
  for (field, t) in (inputOf echoFlows "echo-text").filter (·.1 != "text") do
    check s!"the echo's switch for {field} is the neutral module's" (has cli (switchLine field t))
  let taken := (← fields "fields" (op "fields" [("content", .str "note"), ("fails", names ["Refused"]), ("plain", Json.mkObj [("Taken", .str "note")])])).toOption.getD []
  let fcli := contentOf taken "src/cli.js"
  let fieldFlows ← flowsOf "Tests/data/cli-fields.json"
  expectEq "the fields flow has a switch of each kind" (((inputOf fieldFlows "fields").filter (·.1 != "note")).map (fun (_, t) => kindWord (Emit.switchKind t)))
    ["flag", "json", "json", "json"]
  for (field, t) in (inputOf fieldFlows "fields").filter (·.1 != "note") do
    check s!"the switch for {field} is named and typed as the neutral module says" (has fcli (switchLine field t))
  check "a field's switch is its words with - between" (has fcli "name: \"max-lines\"")
  check "the failing endings are in the module" (has fcli "fails: new Set([\"Refused\"])")
  check "an input that is no record says so"
    (has (contentOf ((← emit "Tests/data/cli-fields.json" "bare" "p" [command "c" (op "bare")]).toOption.getD []) "src/cli.js") "record: false")
  -- The package
  let project := contentOf files "package.json"
  check "package.json has the command as a bin" (has project "\"bin\": {\"fading-echo\": \"./bin/fading-echo.js\"}")
  check "and has none without a command" (!has (contentOf plainFiles "package.json") "\"bin\"")
  check "a command adds no dependency" (!has project "ependencies")
  let launcher := contentOf files "bin/fading-echo.js"
  check "the launcher is a script for Node that runs the command and nothing else"
    (launcher.startsWith "#!/usr/bin/env node\n" && has launcher "import { fadingEcho, main } from \"../src/cli.js\";" && has launcher "await main(fadingEcho);")
  for f in files do
    if f.path.endsWith ".js" && !plainFiles.any (·.path == f.path) then
      check s!"{f.path} says it is generated, with the graph's digest"
        (has f.content "// Generated by flow emit" && has f.content "0119a750a2cdaa25bb3d0d47b25242b6c5d1205d9e990aafa9d2f468c25f0239")
  check "the cases say they are generated" (has (contentOf files "test/fixtures/cli/fading-echo.json") "\"by\": \"flow emit\"")
  -- What may import what
  for f in files do
    if f.path.startsWith "src/" && f.path != "src/cli.js" then
      check s!"{f.path} knows nothing of a command line"
        (Tests.JsEmit.importsOnlyItsOwn f && !has f.content "parseArgs" && !has f.content "argv" && !has f.content "stdin")
  expectEq "src/cli.js imports the package's own files, and of Node only its file system, its process and its arguments"
    ((importsOf cli).filter (fun i => !(i.startsWith "./") && !(nodeImports "src/cli.js").contains i)) []
  check "and it reads standard input as bytes, and decodes them itself" (has cli "new TextDecoder(\"utf-8\", { fatal: true, ignoreBOM: true })")
  -- The cases are the ones every language is given
  let pythons ← IO.FS.readFile "examples/emitted/fading-echo/tests/fixtures/cli/fading-echo.json"
  expectEq "the echo's cases are the bytes Python's package has" (contentOf files "test/fixtures/cli/fading-echo.json") pythons
  let tests := contentOf files "test/cli.test.js"
  for part in ["command(\"fading-echo\", cli.fadingEcho, { flow: \"echo-text\", start: \"split-text\", run: echoText_.run, content: true",
      "import * as echoText_ from \"../src/echo-text.js\";", "import * as codec from \"../src/codec.js\";", "cli.command(",
      "from \"node:test\"", "--no-such-switch-as-this", "usage: "] do
    check s!"the command's tests hold {part}" (has tests part)
  check "the command's tests read the refusals every command is held to, and fail when there is none"
    (has tests "fixture.get(\"refusals\")" && has tests "assert.ok(Array.isArray(refusals) && refusals.length > 0, \"the fixture has no refusal\");")
  check "and the echo's fixture has them" (has (contentOf files "test/fixtures/cli/fading-echo.json") "\"refusals\"")
  -- A name the module has already
  let helpers := topNames cli
  check "a command named process leaves the process"
    (has (contentOf ((← emit "Tests/data/cli-fields.json" "pair" "p" [command "process" (op "pair")]).toOption.getD []) "src/cli.js") "export function process_(argv")
  for taken in ["main", "command", "standardIo", "codec", "process", "parseArgs"] do
    check s!"the module has {taken} at its top" (helpers.contains taken)
  expectEq "every name the module has at its top is one no command's function may take"
    (helpers.filter (fun n => !(Emit.Js.cliNames ++ ["$", "echoText_", "fadingEcho"]).contains n)) []
  for name in ["main", "command", "standard-io", "codec", "read-file-sync", "parse-args", "usage"] do
    let files := (← emit "Tests/data/cli-fields.json" "pair" "p" [command name (op "pair")]).toOption.getD []
    let text := contentOf files "src/cli.js"
    let fn := Emit.Js.lowerCamel name
    check s!"a command named {name} keeps its bin and leaves the module's own {fn}"
      (has (contentOf files "package.json") s!"\"{name}\": \"./bin/{name}.js\"" && has text s!"export function {fn}_2(argv"
        && !has text s!"export function {fn}(argv")
  let both := (← emit "Tests/data/cli-fields.json" "pair" "p" [command "ab" (op "pair"), command "a-b" (op "pair")]).toOption.getD []
  check "two commands have a function, a launcher and a file of cases each"
    (has (contentOf both "src/cli.js") "export function ab(argv" && has (contentOf both "src/cli.js") "export function aB(argv"
      && !(contentOf both "bin/ab.js").isEmpty && !(contentOf both "bin/a-b.js").isEmpty
      && !(contentOf both "test/fixtures/cli/ab.json").isEmpty && !(contentOf both "test/fixtures/cli/a-b.json").isEmpty)
  -- A flow named as the command's module keeps its own, and the command's moves aside
  match emitNamed "cli" "p" [command "c" (op "cli")] withCommand with
  | .error e => check s!"a flow named cli is emitted with a command ({e})" false
  | .ok files =>
    check "a flow named cli keeps src/cli.js, and the command's module has a name of its own"
      (has (contentOf files "src/cli.js") "export const flow = " && has (contentOf files "src/cli_2.js") "export async function main("
        && has (contentOf files "bin/c.js") "from \"../src/cli_2.js\"" && has (contentOf files "test/cli.test.js") "from \"../src/cli_2.js\"")
  -- What the neutral module refuses arrives as it says it
  expectError "a field whose switch is the command's own" (← emit "Tests/data/cli-fields.json" "clash" "p" [command "c" (op "clash")]) ["json", "--json"]
  expectError "two fields with one switch" (← emit "Tests/data/cli-fields.json" "twins" "p" [command "c" (op "twins")]) ["maxLines", "max_lines", "--max-lines"]
  expectError "a flow the package doesn't hold" (← echo (op "order-total")) ["order-total", "echo-text"]
  -- A flow with no case still has its command
  let corpus := (← emit "examples/corpus-check.json" "corpus-check" "corpus-check" [command "corpus-check" (op "corpus-check")]).toOption.getD []
  check "a flow that needs a body has its command, and no case"
    (has (contentOf corpus "src/cli.js") "export function corpusCheck(argv" && has (contentOf corpus "test/fixtures/cli/corpus-check.json") "\"cases\": []")

end Tests.JsCli
