import Tests.Harness
import Tests.Review
import Tests.Emit
import Tests.EmitRest
import Emit
open Tests Flow

/-! `flow emit` in JavaScript: the package, its names, and what its library may import. -/
namespace Tests.JsEmit
open Tests.Review (flowsOf)
open Tests.Emit (readFile has strOf loaded)
open Lean (Json)

def bindingOf (name : String) : IO Emit.Binding := do
  match Emit.Binding.read name (some (← readFile s!"examples/bindings/js/{name}.json")) with
  | .ok b => pure b
  | .error e => do
    check s!"the binding examples/bindings/js/{name}.json is read ({e})" false
    pure { package := name }

def contentOf (files : List Emit.File) (path : String) : String := ((files.find? (·.path == path)).map (·.content)).getD ""

/-- What a file imports from: the text between `from "` and the next `"`, for each. -/
def importsOf (text : String) : List String :=
  ((text.splitOn " from \"").drop 1).map (fun rest => (rest.splitOn "\"").headD "")

def lstrip (s : String) : String := String.ofList (s.toList.dropWhile (· == ' '))

/-- A file's code, without its comments: the lines that are a comment are left out, and so is what follows `//` on a
line of code. -/
def codeOf (text : String) : String :=
  "\n".intercalate (((text.splitOn "\n").filter (fun l =>
    let t := lstrip l
    !(t.startsWith "//" || t.startsWith "/*" || t.startsWith "*"))).map (fun l => (l.splitOn " // ").headD ""))

/-- Whether a file of the library imports only files of the package, and uses nothing of Node's: no module of its
own, no import that names no file of the package, no `require`, no import made while running, and none of the
globals only Node has. -/
def importsOnlyItsOwn (f : Emit.File) : Bool :=
  let code := codeOf f.content
  (importsOf f.content).all (fun i => i.startsWith "./" || i.startsWith "../")
    && !has f.content "node:" && !has code "require(" && !has code "import("
    && !(code.splitOn "\n").any (fun l => (lstrip l).startsWith "import \"" || (lstrip l).startsWith "import '")
    && !(Emit.Js.wordsIn code).any (["process", "Buffer", "__dirname", "__filename", "global", "require"].contains ·)

/-- Whether a path is of a layer over the library: the command's module, or the API's. The manifest's binding says
which the package has, and each is named for what it is. -/
def isLayer (files : List Emit.File) (path : String) : Bool :=
  let has := fun (p : String) => files.any (·.path == p)
  (path.startsWith "src/cli" && path.endsWith ".js" && has "test/cli.test.js" && (files.find? (·.path == path)).any (fun f => Tests.Emit.has f.content "parseArgs"))
    || (path.startsWith "src/api-" && path.endsWith ".js" && has "test/api.test.js")

/-- Whether each line `starts` picks has `wants` in the comment that ends on the line above it. -/
def documented (text : String) (starts : String → Bool) (wants : String) : Bool :=
  let lines := text.splitOn "\n"
  (List.range lines.length).all (fun i =>
    !starts (lstrip (lines.getD i "")) || (
      let before := (lines.take i).reverse
      let inside := before.takeWhile (fun l => !has l "/**")
      let opening := (before.drop inside.length).headD ""
      has (before.headD "") "*/" && has opening "/**" && (inside.drop 1).all (fun l => (lstrip l).startsWith "*")
        && (opening :: inside).any (has · wants)))

/-- A golden package is exactly what `flow emit` gives. -/
def golden (name path flow verdict : String) : IO (List Emit.File) := do
  let flows ← flowsOf path
  let file ← readFile path
  let b ← bindingOf name
  match Emit.package file flows flow b verdict with
  | .ok files => do
    Tests.Emit.golden s!"js/{name}" files
    check s!"js/{name}: no file of the library imports from Node, or from another package"
      ((files.filter (fun f => f.path.startsWith "src/" && !isLayer files f.path)).all importsOnlyItsOwn)
    let own := files.filter (fun f => f.path.startsWith "src/" && f.path != "src/runtime.js")
    expectEq s!"js/{name}: no line of the package's own modules runs to a thousand characters"
      (own.filterMap (fun f => ((f.content.splitOn "\n").find? (·.length >= 1000)).map (fun l => (f.path, l.length)))) []
    expectEq s!"js/{name}: every function a module gives says what it takes and what it returns"
      ((own.filter (fun f => !documented f.content (·.startsWith "export function ") "@returns"
        || !documented f.content (fun l => l.startsWith "export function " && !has l "() {") "@param")).map (·.path)) []
    expectEq s!"js/{name}: every class says what it is made from"
      ((own.filter (fun f => !documented f.content (fun l => l.startsWith "constructor(fields)" || l.startsWith "constructor(value)") "@param")).map (·.path)) []
    expectEq s!"js/{name}: the same call gives the same files" (Emit.package file flows flow b verdict).toOption (some files)
    pure files
  | .error e => do
    check s!"js/{name} is emitted with its binding ({e})" false
    pure []

/-- A flow whose names JavaScript keeps for itself, or that fall together in its cases. -/
def awkward : String :=
  "{\"flows\":[{\"name\":\"class\",\"start\":\"function\",\"nodes\":[{\"name\":\"function\",\"kind\":\"function\","
  ++ "\"in\":\"{ constructor: Int, aTotal: Int, atotal: Int, a_total: Int, delete: Int }\",\"out\":\"| Done { class: Int } | Object\",\"ends\":[\"Done\",\"Object\"],"
  ++ "\"transform\":\"if in.delete == 0 then Object else Done({ class: in.constructor + in.aTotal + in.atotal + in.a_total })\"}]}]}"

def runEcho : IO Unit := do
  let files ← golden "fading-echo" "examples/fading-echo.json" "echo-text" "sound"
  expectEq "the echo's package has the design's files" (files.map (·.path))
    ["bin/fading-echo.js", "flow-directions.json", "flow-manifest.json", "package.json", "src/cli.js", "src/codec.js", "src/echo-text.js", "src/echo-words.js",
     "src/index.js", "src/runtime.js", "src/types.js", "test/cli.test.js", "test/exports.test.js", "test/fixtures/cli/fading-echo.json", "test/fixtures/echo-text/nodes/split-text.json",
     "test/fixtures/echo-text/run.json", "test/fixtures/echo-words/nodes/fade.json", "test/fixtures/echo-words/nodes/join.json",
     "test/fixtures/echo-words/run.json", "test/fixtures/reads.json", "test/flow-echo-text.test.js",
     "test/flow-echo-words.test.js", "test/harness.js", "test/reads.test.js", "test/runtime.test.js"]
  let manifest := (Json.parse (contentOf files "flow-manifest.json")).toOption.getD .null
  let listed := ((manifest.getObjValAs? (Array Json) "files").toOption.getD #[]).toList.map (fun j => (strOf j "path", strOf j "sha256"))
  expectEq "the manifest lists every other file with the hash of its content" listed
    ((files.filter (·.path != "flow-manifest.json")).map (fun f => (f.path, Emit.sha256Text f.content)))
  let file ← readFile "examples/fading-echo.json"
  expectEq "and says what it was made from"
    (strOf manifest "digest", strOf manifest "generator", strOf manifest "verdict", strOf (Tests.Emit.valOf manifest "binding") "language")
    (Emit.digestOf file, Emit.version, "sound", "javascript")
  let header := Emit.Js.headerLine (Emit.digestOf file)
  check "every JavaScript file starts with the header, which names the digest and the version"
    (files.all (fun f => !f.path.endsWith ".js" || f.content.startsWith (header ++ "\n")
        || (f.path.startsWith "bin/" && f.content.startsWith ("#!/usr/bin/env node\n" ++ header ++ "\n")))
      && has header (Emit.digestOf file) && has header Emit.version)
  check "and every JSON file says it is generated" (files.all (fun f => !f.path.endsWith ".json" || has f.content "\"generated\""))
  check "a function node is a function of its module" (has (contentOf files "src/echo-text.js") "export function splitText(input) {")
  check "a flow that runs another imports its module" (has (contentOf files "src/echo-text.js") "import * as sub_echoWords from \"./echo-words.js\";")
  check "a whole number is a bigint" (has (contentOf files "src/echo-words.js") "seen: 0n")
  check "the binding's name stands for its two flows, by the class of the input"
    (has (contentOf files "src/index.js") "export function echo(input, given) {"
      && has (contentOf files "src/index.js") "if (input instanceof T.SplitTextInput) return echoText_.run(input, given);")
  check "a test file for each flow" (has (contentOf files "test/flow-echo-words.test.js") "functionNode(subject, \"fade\", false);")
  check "every package holds the runtime's own tests" (contentOf files "test/runtime.test.js" == header ++ "\n" ++ Emit.Js.runtimeTestModule)
  expectEq "the runtime's tests are Emit/Js/runtime/runtime.test.js as it is" Emit.Js.runtimeTestModule (← IO.FS.readFile "Emit/Js/runtime/runtime.test.js")
  for (name, text) in Emit.Js.runtimeParts do
    expectEq s!"the runtime holds Emit/Js/runtime/{name} as it is. Build Emit.Js.Runtime again after a change to it"
      text (← IO.FS.readFile s!"Emit/Js/runtime/{name}")
  expectEq "and the harness" Emit.Js.harnessModule (← IO.FS.readFile "Emit/Js/runtime/harness.js")

def runNames : IO Unit := do
  let source := Tests.Command.parse awkward
  let echo ← bindingOf "fading-echo"
  let b : Emit.Binding := { echo with package := "awkward", flow := none, exports := [], interfaces := [] }
  match (loaded awkward).bind (fun flows => Emit.package source flows "class" b "open") with
  | .error e => check s!"a flow with awkward names is emitted ({e})" false
  | .ok files => do
    let types := contentOf files "src/types.js"
    check "a field that would change what its object is gains a line after it" (has types "this.constructor_ = fields.constructor_;")
    check "two fields that differ only in their case each get a name" (has types "this.aTotal = fields.aTotal;" && has types "this.atotal = fields.atotal;")
    check "and two that camel case brings together" (has types "this.aTotal_2 = fields.aTotal_2;")
    check "a field may have a name JavaScript keeps, as a property may" (has types "this.delete = fields.delete;" && has types "this.class = fields.class;")
    check "a case named as a global gets a name of its own" (has types "export class Object_ {" && !has types "export class Object {")
    let module := contentOf files "src/class.js"
    check "a node named with a reserved word gets a name of its own" (has module "export function function_(input) {")
    check "and the code reads each field by its own name"
      (has module "(((input.constructor_ + input.aTotal) + input.atotal) + input.aTotal_2)")
    check "a flow named with a reserved word gets a name of its own" (has (contentOf files "src/index.js") "export * as class_ from \"./class.js\";")
    check "no file of the library imports from Node" ((files.filter (·.path.startsWith "src/")).all importsOnlyItsOwn)
  for (what, line) in [("imports a module by its name alone", "import \"left-pad\";"), ("imports while it runs", "const x = await import(name);"),
      ("calls require", "const fs = require(\"fs\");"), ("reads process", "const home = process.env.HOME;"),
      ("uses Buffer", "const b = Buffer.from(\"a\");"), ("reads __dirname", "const here = __dirname;"), ("reads global", "global.x = 1;")] do
    check s!"a library file that {what} is seen" (!importsOnlyItsOwn { path := "src/x.js", content := "// A file.\n" ++ line ++ "\n" })
  check "and a comment that names one of them is not" (importsOnlyItsOwn { path := "src/x.js", content := "// Never the process, nor require(x).\nconst a = 1; // global\n" })
  check "a library file that imports from Node is seen" (!importsOnlyItsOwn { path := "src/x.js", content := "import fs from \"node:fs\";\n" })
  check "and one that imports another package" (!importsOnlyItsOwn { path := "src/x.js", content := "import x from \"left-pad\";\n" })
  expectEq "a text is a JavaScript string, with what a source can't hold escaped" (Emit.Js.jsString "a\"b\\c\n\u2028é😀")
    "\"a\\\"b\\\\c\\n\\u2028é😀\""

def runScalars : IO Unit := do
  for s in Scalar.all do
    match Emit.Js.scalarTable.lookup s with
    | none => check s!"{s.name} has a row in JavaScript's table of scalars" false
    | some row =>
      check s!"{s.name} has a row in JavaScript's table of scalars, and the runtime has its codec"
        (has Emit.Js.runtimeModule s!"export const {row.codec} = ")
  let files ← golden "shapes" "examples/emitted/shapes.json" "json" "open"
  check "a node that has no transform has a body file, made once"
    (files.any (fun f => f.path == "src/bodies/choose/pick.js" && f.once) && Emit.Js.isBody "src/bodies/choose/pick.js"
      && !Emit.Js.isBody "src/choose.js")
  check "two nodes that camel case brings together each get a function"
    (has (contentOf files "src/json.js") "export function a1(input) {" && has (contentOf files "src/json.js") "export function a1_2(input) {")
  check "a part that calls a provided interface is never one JavaScript may skip"
    (has (contentOf files "src/short.js") "$.and(false, provided.shapesEven(input.x))")
  check "an interface with no default has no answer" (has (contentOf files "src/provided.js") "throw new $.NoAnswer(\"shapes.weight\", [name]);")

/-- A flow with two lets, one inside the other. -/
def letFlow : String :=
  "{\"flows\":[{\"name\":\"lets\",\"start\":\"work\",\"nodes\":[{\"name\":\"work\",\"kind\":\"function\","
  ++ "\"in\":\"{ a: Int }\",\"out\":\"| Done { b: Int }\",\"ends\":[\"Done\"],"
  ++ "\"transform\":\"let spare = in.a + 1 in let more = spare * 2 in Done({ b: spare + more })\"}]}]}"

/-- A flow and a node named `then`, which a module may not export: importing it would wait for ever. -/
def thenFlow : String :=
  "{\"flows\":[{\"name\":\"then\",\"start\":\"then\",\"nodes\":[{\"name\":\"then\",\"kind\":\"function\","
  ++ "\"in\":\"{ a: Int }\",\"out\":\"| Done { b: Int }\",\"ends\":[\"Done\"],\"transform\":\"Done({ b: in.a })\"}]}]}"

def emitted (source : String) (flow : String) (b : Emit.Binding) : Except String (List Emit.File) :=
  (loaded source).bind (fun flows => Emit.package (Tests.Command.parse source) flows flow b "open")

def runReview : IO Unit := do
  let echo ← bindingOf "fading-echo"
  let plain : Emit.Binding := { echo with package := "plain", flow := none, exports := [], interfaces := [] }
  -- Finding 6: a let is a block that names its value before the code that uses it.
  match emitted letFlow "lets" plain with
  | .error e => check s!"a flow with lets is emitted ({e})" false
  | .ok files =>
    check "a let is a block: its value is named on a line of its own, before the code that uses it, and one let inside another is indented"
      (has (contentOf files "src/lets.js") ("  return (() => {\n    const spare = (input.a + 1n);\n    return (() => {\n      const more = (spare * 2n);\n"
        ++ "      return new T.Done(new T.DoneValue({ b: (spare + more) }));\n    })();\n  })();\n}"))
  -- Finding 7: nothing a module exports is named `then`.
  match emitted thenFlow "then" plain with
  | .error e => check s!"a flow named then is emitted ({e})" false
  | .ok files =>
    check "a node named then is a function with a name of its own" (has (contentOf files "src/then.js") "export function then_(input) {"
      && !has (contentOf files "src/then.js") "export function then(")
    check "and a flow named then is given by a name of its own" (has (contentOf files "src/index.js") "export * as then_ from \"./then.js\";"
      && !has (contentOf files "src/index.js") " as then ")
  match emitted thenFlow "then" { plain with exports := [{ name := "then", flows := ["then"] }] } with
  | .ok _ => check "a binding that exports the name then is refused" false
  | .error e => check s!"a binding that exports the name then is refused, and told why ({e})" (has e "then" && has e "import")
  -- Finding 8: a provided interface's method never hides what every object has.
  expectEq "a provided interface's method never hides a member every object has"
    (["value.of", "to.string", "then", "constructor", "has.own.property", "hash.sha256", "class"].map Emit.Js.providedFn)
    ["valueOf_", "toString_", "then_", "constructor_", "hasOwnProperty_", "hashSha256", "class_"]
  -- Finding 5: an unwritten body is told apart from a body with no answer.
  let shapes ← golden "shapes" "examples/emitted/shapes.json" "json" "open"
  let pick := contentOf shapes "src/bodies/choose/pick.js"
  check "a body nobody has written throws the runtime's NoBody, with the node and the flow" (has pick "  throw new $.NoBody(\"pick\", \"choose\");\n}"
    && !has pick "return undefined")
  check "and its tests skip on that, and on nothing else" (has Emit.Js.harnessModule "if (!(fault instanceof $.NoBody)) throw fault;"
    && has Emit.Js.harnessModule "t.skip(\"the body isn't written yet\");")
  check "the package gives NoBody" (has (contentOf shapes "src/index.js") " NoBody, ")
  -- Finding 4: JavaScript's types are JSDoc comments.
  check "a body's comment names the types of its input and of its output" (has pick " * @param {T.CountInput} input\n"
    && has pick " * @returns {T.PickOutput | null | Promise<T.PickOutput | null>}")
  let order ← golden "order" "examples/order.json" "order-total" "sound"
  let types := contentOf order "src/types.js"
  check "a record's class lists its fields with their types, a scalar by the runtime's class"
    (has types ("export class TotalInputLinesItem {\n  /** @param {{ sku: string, price: import(\"./runtime.js\").Decimal, quantity: bigint }} fields */\n  constructor(fields) {"))
  check "a list is an array of its element's type, and a record its class" (has types "lines: TotalInputLinesItem[]")
  check "a case's class says what it carries" (has types "export class Priced {\n  /** @param {PricedValue} value */\n  constructor(value) {")
  check "a union has a name, which is its cases" (has types "/** @typedef {Priced | Empty} TotalOutput")
  check "a map is a Map of its key and its value" (has types "units: Map<string, bigint>")
  let module := contentOf order "src/order-total.js"
  check "a node's function says what it takes and what it gives" (has module (" * @param {T.TotalInput} input\n * @returns {T.TotalOutput}\n */\nexport function total(input) {"))
  check "and run says how it rests" (has module (" * @param {T.TotalInput} input\n * @param {{ supplied?: object, provided?: object }} [given]\n * @returns {Promise<$.Rest>}\n */\nexport function run(input, given = {}) {"))
  let ops ← golden "ops" "examples/emitted/ops.json" "ops" "sound"
  let provided := contentOf ops "src/provided.js"
  check "a provided interface's method says what it takes and what it gives"
    (has provided ("   * @param {Uint8Array} data\n   * @returns {Uint8Array}\n   */\n  hashSha256(data) {")
      && has provided "   * @param {$.Instant} at\n   * @param {string} zone\n   * @returns {T.ZonesCalledValueLocal | null}\n   */\n  zoneToLocal(at, zone) {")
  check "an interface with no answer says the same" (has provided "   * @param {string} text\n   * @param {string} locale\n   * @returns {string}\n   */\n  localeUpper(text, locale) {")
  check "every method of the provided says what it returns" (documented provided (fun l => l.endsWith ") {" && !l.startsWith "export " && !l.startsWith "if " && !l.startsWith "for ") "@returns")
  let fading ← golden "fading-echo" "examples/fading-echo.json" "echo-text" "sound"
  check "a name that stands for several flows says which inputs it takes"
    (has (contentOf fading "src/index.js") (" * @param {T.SplitTextInput | T.FadeInput} input\n * @param {{ supplied?: object, provided?: object }} [given]\n"
      ++ " * @returns {Promise<import(\"./runtime.js\").Rest>}\n */\nexport function echo(input, given) {"))
  check "the runtime names how a run rests" (has Emit.Js.runtimeModule "@typedef {Ended | HandedOff | NoEdge | Waiting | Unanswered | UnansweredCall} Rest")
  -- A direction of another language's is refused, by the reader and by the generator itself.
  let python ← readFile "examples/bindings/fading-echo.json"
  let js ← readFile "examples/bindings/js/fading-echo.json"
  let part := fun (j : Json) (name : String) => (j.getObjVal? name).toOption.getD .null
  let source ← readFile "examples/fading-echo.json"
  let flows ← flowsOf "examples/fading-echo.json"
  for slot in ["command", "api"] do
    let asked := js.setObjVal! "profile" ((part js "profile").setObjVal! slot (part (part python "profile") slot))
    check s!"a JavaScript binding whose profile gives Python's direction for {slot} is refused"
      (match Emit.Binding.read "echo" (some asked) with
        | .error _ => true
        | .ok b => (Emit.package source flows "echo-text" b "sound").toOption.isNone)
  for slot in ["command", "api"] do
    let term := some echo.profile.naming
    let profile : Emit.Profile := if slot == "command" then { echo.profile with command := term } else { echo.profile with api := term }
    let forced : Emit.Binding := { echo with profile := profile }
    match Emit.Js.package source flows "echo-text" forced "sound" with
    | .ok _ => check s!"the JavaScript generator itself refuses a direction for {slot} that isn't one of its own" false
    | .error e => check s!"the JavaScript generator itself refuses a direction for {slot} that isn't one of its own ({e})" (has e "library")

def jsFn (op : Flow.Op) (ts : List Flow.Ty) : Option String :=
  (Emit.Js.Op.js op ts).map (fun
    | .fn name => name
    | .classed _ name => name
    | .rounding name => name)

def runOps : IO Unit := do
  -- An operation with no JavaScript for any of its types is named. One with JavaScript for some is named with the rest.
  let without := Flow.Op.all.flatMap (fun op =>
    let all := Tests.EmitRest.acceptedBy op
    let lacking := all.filter (fun ts => (jsFn op ts).isNone)
    if lacking.isEmpty then [] else if lacking.length == all.length then [op.name]
    else lacking.map (fun ts => s!"{op.name} ({", ".intercalate (ts.map Flow.Ty.show)})"))
  expectEq "every operation has a row in JavaScript's table" without []
  let named := (Flow.Op.all.flatMap (fun op => (Tests.EmitRest.acceptedBy op).filterMap (jsFn op))).eraseDups
  expectEq "and each row names a function the runtime has" (named.filter (fun name => !has Emit.Js.runtimeModule s!"export function {name}(")) []

def runProvided : IO Unit := do
  let answered := Emit.Js.vocabulary.libraryAnswers
  expectEq "every interface the vocabulary says the runtime answers has an answer, and no other standard interface has"
    ((Flow.standardProvided.map (·.name)).filter (fun i => (Emit.Js.standardDefault i).isSome)) (Flow.standardProvided.map (·.name) |>.filter answered.contains)
  expectEq "and each answer names a function the runtime has"
    ((answered.filterMap Emit.Js.standardDefault).map (·.fn) |>.filter (fun name => !has Emit.Js.runtimeModule s!"export function {name}(")) []
  let ops ← golden "ops" "examples/emitted/ops.json" "ops" "sound"
  let manifest := (Json.parse (contentOf ops "flow-manifest.json")).toOption.getD .null
  let provided := ((manifest.getObjValAs? (Array Json) "provided").toOption.getD #[]).toList
  expectEq "ops: the manifest says which interfaces the package answers itself, and which it leaves"
    ((provided.filter (fun p => (p.getObjValAs? String "default").toOption.isNone)).map (strOf · "interface"))
    ["locale.upper", "locale.lower", "locale.compare", "ops.even", "ops.next"]
  check "the runtime's answer is a method of the standard provided" (has (contentOf ops "src/provided.js") "return $.sha256(data);")
  check "an answer that makes a record is given the record's class, and one that rounds the class of each way to round"
    (has (contentOf ops "src/provided.js") "return $.zoneToLocal(T.ZonesCalledValueLocal, at, zone);"
      && has (contentOf ops "src/provided.js") "return $.floatToDecimal({ HalfEven: T.HalfEven, HalfUp: T.HalfUp, Down: T.Down, Up: T.Up, Floor: T.Floor, Ceiling: T.Ceiling }, x, scale, mode);")
  let _ ← golden "corpus-check" "examples/corpus-check.json" "corpus-check" "sound"
  let _ ← golden "order" "examples/order.json" "order-total" "sound"
  let _ ← golden "loan-approval" "examples/loan-approval.json" "loan-approval" "sound"
  let _ ← golden "label" "examples/label.json" "label-file" "sound"

def runZones : IO Unit := do
  let earlier ← golden "zones" "examples/zones.json" "zones" "sound"
  let later ← golden "zones-later" "examples/zones.json" "zones" "sound"
  check "zones gives the earlier instant of a local time that comes twice" (has (contentOf earlier "src/provided.js") "return $.zoneToInstantEarlier(date, time, zone);")
  check "and zones-later the later" (has (contentOf later "src/provided.js") "return $.zoneToInstantLater(date, time, zone);")
  check "which its test is told" (has (contentOf later "test/provided.test.js") "providedInterface(subject, \"zone.to_instant\", true, true);"
    && has (contentOf earlier "test/provided.test.js") "providedInterface(subject, \"zone.to_instant\", true, false);")
  let b1 ← bindingOf "zones"
  let b2 ← bindingOf "zones-later"
  check "the two bindings of zones differ in one direction, and so in their digests"
    ((b2.answers "zone.to_instant").term == "flow-bind-js:later-instant" && (b1.answers "zone.to_instant").term == "flow-bind-js:earlier-instant"
      && b1.digest != b2.digest)
  expectEq "and the two packages differ only in what that direction decides"
    ((earlier.zip later).filterMap (fun ((x : Emit.File), (y : Emit.File)) => if x.content == y.content then none else some x.path))
    ["flow-directions.json", "flow-manifest.json", "src/provided.js", "test/provided.test.js"]

def run : IO Unit := do
  runZones
  runEcho
  runNames
  runScalars
  runOps
  runProvided
  runReview

end Tests.JsEmit
