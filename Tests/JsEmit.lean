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

/-- Whether a file of the library imports only files of the package, and nothing of Node's. -/
def importsOnlyItsOwn (f : Emit.File) : Bool :=
  (importsOf f.content).all (fun i => i.startsWith "./" || i.startsWith "../")
    && !has f.content "node:" && !has f.content "require(" && !has f.content "import("

/-- A golden package is exactly what `flow emit` gives. -/
def golden (name path flow verdict : String) : IO (List Emit.File) := do
  let flows ← flowsOf path
  let file ← readFile path
  let b ← bindingOf name
  match Emit.package file flows flow b verdict with
  | .ok files => do
    Tests.Emit.golden s!"js/{name}" files
    check s!"js/{name}: no file of the library imports from Node, or from another package"
      ((files.filter (·.path.startsWith "src/")).all importsOnlyItsOwn)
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
    ["flow-directions.json", "flow-manifest.json", "package.json", "src/codec.js", "src/echo-text.js", "src/echo-words.js",
     "src/index.js", "src/runtime.js", "src/types.js", "test/exports.test.js", "test/fixtures/echo-text/nodes/split-text.json",
     "test/fixtures/echo-text/run.json", "test/fixtures/echo-words/nodes/fade.json", "test/fixtures/echo-words/nodes/join.json",
     "test/fixtures/echo-words/run.json", "test/fixtures/reads.json", "test/flow-echo-text.test.js",
     "test/flow-echo-words.test.js", "test/harness.js", "test/reads.test.js"]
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
    (files.all (fun f => !f.path.endsWith ".js" || f.content.startsWith (header ++ "\n")) && has header (Emit.digestOf file) && has header Emit.version)
  check "and every JSON file says it is generated" (files.all (fun f => !f.path.endsWith ".json" || has f.content "\"generated\""))
  check "a function node is a function of its module" (has (contentOf files "src/echo-text.js") "export function splitText(input) {")
  check "a flow that runs another imports its module" (has (contentOf files "src/echo-text.js") "import * as sub_echoWords from \"./echo-words.js\";")
  check "a whole number is a bigint" (has (contentOf files "src/echo-words.js") "seen: 0n")
  check "the binding's name stands for its two flows, by the class of the input"
    (has (contentOf files "src/index.js") "export function echo(input, given) {"
      && has (contentOf files "src/index.js") "if (input instanceof T.SplitTextInput) return echoText_.run(input, given);")
  check "a test file for each flow" (has (contentOf files "test/flow-echo-words.test.js") "functionNode(subject, \"fade\", false);")
  for (name, text) in Emit.Js.runtimeParts do
    expectEq s!"the runtime holds Emit/Js/runtime/{name} as it is. Build Emit.Js.Runtime again after a change to it"
      text (← IO.FS.readFile s!"Emit/Js/runtime/{name}")
  expectEq "and the harness" Emit.Js.harnessModule (← IO.FS.readFile "Emit/Js/runtime/harness.js")

def runNames : IO Unit := do
  let source := Tests.Command.parse awkward
  let echo ← bindingOf "fading-echo"
  let b : Emit.Binding := { echo with package := "awkward", flow := none, exports := [] }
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

end Tests.JsEmit
