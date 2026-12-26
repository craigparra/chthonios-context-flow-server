import Tests.Harness
import Tests.Review
import Tests.Emit
import Emit
open Tests Flow

/-! `flow emit` with a binding of Rust: the package, its names, and what it holds of the runtime. -/
namespace Tests.RsEmit
open Tests.Review (flowsOf)
open Tests.Emit (readFile has loaded)
open Lean (Json)

def text (files : List Emit.File) (path : String) : String := ((files.find? (·.path == path)).map (·.content)).getD ""

/-- A package emitted with the binding in `examples/bindings/rs/`, or no files and a failure that says why. -/
def emitted (name path flow verdict : String) : IO (List Emit.File) := do
  let flows ← flowsOf path
  let file ← readFile path
  let bound ← readFile s!"examples/bindings/rs/{name}.json"
  match (Emit.Binding.read path (some bound)).bind (fun b => Emit.package file flows flow b verdict) with
  | .ok files => pure files
  | .error e =>
    check s!"{name} is emitted as Rust ({e})" false
    pure []

/-- The checked-in package is what `flow emit` gives, and holds no other file. -/
def golden (name : String) (files : List Emit.File) : IO Unit := do
  let dir : System.FilePath := "examples/emitted/rs" / name
  if !(← dir.pathExists) then
    check s!"the golden package examples/emitted/rs/{name} is there" false
    return
  let mut differs : Option String := none
  for f in files do
    let path := dir / f.path
    if differs.isNone then
      if !(← path.pathExists) then differs := some f.path
      else if (← IO.FS.readFile path) != f.content then differs := some f.path
  expectEq s!"rs/{name}: the golden package is what flow emit gives. Run tools/emit_golden_rs.sh after a change to the generator" differs none
  expectEq s!"rs/{name}: and holds no other file" ((← Tests.Emit.filesUnder dir).toArray.qsort (· < ·)).toList
    ((files.map (·.path)).toArray.qsort (· < ·)).toList

/-- A flow whose names Rust reserves, and names that differ only in case or separator. -/
def awkward : String := (Json.mkObj [("flows", .arr #[Json.mkObj [("name", "loop"), ("start", "fn"),
  ("nodes", .arr #[
    Json.mkObj [("name", "fn"), ("kind", "function"), ("in", "{ fn: Int, self: Int, nameX: Int, name_x: Int }"),
      ("out", "| Self { struct: Int } | Done"), ("ends", .arr #["Done"]),
      ("transform", "let impl = in.fn + in.self + in.nameX + in.name_x in if impl < 0 then Done else Self({ struct: impl })")],
    Json.mkObj [("name", "a-b"), ("kind", "function"), ("in", "{ struct: Int }"), ("out", "| Done"), ("ends", .arr #["Done"]), ("transform", "Done")],
    Json.mkObj [("name", "a_b"), ("kind", "function"), ("in", "{ struct: Int }"), ("out", "| Done"), ("ends", .arr #["Done"]), ("transform", "Done")]]),
  ("edges", .arr #[
    Json.mkObj [("name", "mod"), ("from", "fn"), ("case", "Self"), ("to", "a-b"), ("guard", "0 < out.struct"), ("bind", "out")],
    Json.mkObj [("name", "crate"), ("from", "fn"), ("case", "Self"), ("to", "a_b"), ("guard", "out.struct <= 0"), ("bind", "out")]])]])]).compress

def runPackage : IO Unit := do
  let files ← emitted "fading-echo" "examples/fading-echo.json" "echo-text" "sound"
  let paths := files.map (·.path)
  for p in ["Cargo.toml", "src/lib.rs", "src/flows/echo_text.rs", "src/flows/echo_words.rs", "src/json.rs", "src/rt.rs", "src/ops.rs",
      "src/codec.rs", "src/types.rs", "src/rest.rs", "tests/fixtures/echo-text/nodes/split-text.json",
      "tests/fixtures/echo-words/nodes/fade.json", "tests/fixtures/echo-words/nodes/join.json", "tests/fixtures/echo-text/run.json",
      "tests/fixtures/echo-words/run.json", "tests/fixtures/reads.json", "tests/flow_echo_text.rs", "tests/flow_echo_words.rs",
      "tests/reads.rs", "flow-manifest.json", "flow-directions.json"] do
    check s!"the echo's Rust package has {p}" (paths.contains p)
  expectEq "its paths are in order" paths (paths.toArray.qsort (· < ·)).toList
  let manifest := (Json.parse (text files "flow-manifest.json")).toOption.getD .null
  let listed := ((manifest.getObjValAs? (Array Json) "files").toOption.getD #[]).toList.map (fun f =>
    ((f.getObjValAs? String "path").toOption.getD "", (f.getObjValAs? String "sha256").toOption.getD ""))
  expectEq "the manifest lists every other file with its SHA-256" listed
    ((files.filter (·.path != "flow-manifest.json")).map (fun f => (f.path, Emit.sha256Text f.content)))
  for key in ["generated", "generator", "digest", "flow", "flows", "binding", "bound", "bindingDigest", "verdict", "bodies", "files", "provided", "missing", "cut"] do
    check s!"the manifest keeps Python's key {key}" (manifest.getObjVal? key).isOk
  let directions := (Json.parse (text files "flow-directions.json")).toOption.getD .null
  for key in ["generated", "binding", "profile", "digest", "bodies", "provided"] do
    check s!"the directions file keeps Python's key {key}" (directions.getObjVal? key).isOk
  let again ← emitted "fading-echo" "examples/fading-echo.json" "echo-text" "sound"
  check "emitting twice gives the same files" (again == files && !files.isEmpty)
  let digest := Emit.digestOf (← readFile "examples/fading-echo.json")
  check "every file says it is generated, with the graph's digest" (files.all (fun f => has f.content digest))
  check "no file of the echo is made once" (files.all (fun f => !f.once && !Emit.Rs.isBody f.path))
  let cargo := text files "Cargo.toml"
  check "Cargo.toml names the package and its library" (has cargo "name = \"fading-echo\"" && has cargo "name = \"fading_echo\"")
  check "and num-bigint with its exact version, and no other crate"
    (has cargo "[dependencies]\nnum-bigint = \"=0.5.1\"\n" && !has cargo "regex" && !has cargo "serde")
  let sources := files.filter (fun f => f.path.startsWith "src/")
  check "the library forbids unsafe code" (has (text files "src/lib.rs") "#![forbid(unsafe_code)]")
  check "and holds none, and nothing that panics"
    (sources.all (fun f => !has f.content "unsafe {" && !has f.content "unsafe fn" && !has f.content ".unwrap()" && !has f.content ".expect("
      && !has f.content "panic!(" && !has f.content "todo!(" && !has f.content "unimplemented!(" && !has f.content "unreachable!("))
  check "a record is a struct that derives Clone, Debug and PartialEq"
    (has (text files "src/types.rs") "#[derive(Clone, Debug, PartialEq)]\npub struct SplitTextInput {\n    pub text: String,\n    pub delimiter: Option<String>,\n    pub separator: Option<String>,\n}")
  check "a union is an enum, and the same structure shares a type"
    (has (text files "src/types.rs") "#[derive(Clone, Debug, PartialEq)]\npub enum SplitTextOutput {\n    Pieces(types::FadeInput),\n}")
  check "a run gives a Result" (has (text files "src/flows/echo_text.rs") "pub fn run(input: &types::SplitTextInput, cx: &Context) -> Result<Rest, Fault> {")
  check "one exported name for two flows is a function over a trait their inputs have"
    (has (text files "src/exports.rs") "pub fn echo<I: EchoInput>(input: &I, cx: &Context) -> Result<Rest, Fault> {"
      && has (text files "src/exports.rs") "impl EchoInput for types::SplitTextInput {"
      && has (text files "src/exports.rs") "impl EchoInput for types::FadeInput {")
  golden "fading-echo" files
  let echo ← flowsOf "examples/fading-echo.json"
  let bound := (Emit.Binding.read "x" (some (← readFile "examples/bindings/rs/fading-echo.json"))).toOption.getD { package := "x" }
  expectError "a binding of Rust with a command is refused until Rust has one"
    ((Emit.Rs.package (← readFile "examples/fading-echo.json") echo "echo-text"
      { bound with interfaces := [{ kind := "command", name := "echo", operations := [] }] } "sound").map (·.length)) ["no command or API"]
  for (name, source) in Emit.Rs.runtimeSources do
    expectEq s!"the generator holds Emit/Rs/runtime/{name} as it is. Build Emit.Rs.Runtime again after a change to it"
      (source == (← IO.FS.readFile s!"Emit/Rs/runtime/{name}")) true

/-- Review Focus 1: a name Rust reserves, and two names that differ only in case or separator. -/
def runNames : IO Unit := do
  expectEq "a Rust literal holds the text exactly" (Emit.Rs.rsString "a\"b\\c\né☃😀") "\"a\\\"b\\\\c\\n\\u{e9}\\u{2603}\\u{1f600}\""
  expectEq "a word Rust reserves is a raw identifier, and the four that can't be one gain a line"
    (["fn", "type", "self", "Self", "super", "crate", "plain"].map Emit.Rs.ident) ["r#fn", "r#type", "self_", "Self_", "super_", "crate_", "plain"]
  expectEq "two fields that differ only in case or separator each get a name"
    (Emit.Rs.rsFields (Fields.ofList [("fn", .int), ("self", .int), ("nameX", .int), ("name_x", .int), ("class", .int), ("class_", .int), ("__x", .int)]))
    [("fn", "r#fn"), ("self", "self_"), ("nameX", "name_x"), ("name_x", "name_x_2"), ("class", "class"), ("class_", "class_2"), ("__x", "x")]
  expectEq "and two cases" (Emit.Rs.rsCases (Fields.ofList [("Self", Ty.unit), ("AB", Ty.unit), ("Ab", Ty.unit), ("a_b", Ty.unit)]))
    [("Self", "Self_"), ("AB", "AB"), ("Ab", "Ab"), ("a_b", "AB2")]
  let flows := (loaded awkward).toOption.getD []
  check "the flow of awkward names loads" (!flows.isEmpty)
  let bound ← readFile "examples/bindings/rs/fading-echo.json"
  let binding := Json.mkObj [("binding", "names-rust"), ("package", "names"), ("profile", (bound.getObjVal? "profile").toOption.getD .null)]
  let file := (Json.parse awkward).toOption.getD .null
  match (Emit.Binding.read "names.json" (some binding)).bind (fun b => Emit.package file flows "loop" b "open") with
  | .error e => check s!"the flow of awkward names is emitted ({e})" false
  | .ok files =>
    let paths := files.map (·.path)
    check "a flow named with a reserved word has its module" (paths.contains "src/flows/loop.rs" && has (text files "src/lib.rs") "    pub mod r#loop;")
    let types := text files "src/types.rs"
    check "a field named with a reserved word is a raw identifier" (has types "    pub r#fn: rt::BigInt,\n" && has types "    pub r#struct: rt::BigInt,\n")
    check "a field named self gains a line" (has types "    pub self_: rt::BigInt,\n")
    check "two fields that differ only in case each get a name" (has types "    pub name_x: rt::BigInt,\n    pub name_x_2: rt::BigInt,\n")
    check "a case named Self gains a line" (has types "    Self_(types::")
    let flow := text files "src/flows/loop.rs"
    check "a node named with a reserved word has its function" (has flow "pub fn node_fn(")
    check "two nodes that differ only in separator each get a function" (has flow "pub fn node_a_b(" && has flow "pub fn node_a_b_2(")
    check "an edge named with a reserved word has its function" (has flow "pub fn bind_mod(" && has flow "pub fn bind_crate(")
    check "a name bound with a reserved word is a name of its own" (has flow "let v_impl = ")
    check "and each node has its fixture file" (paths.contains "tests/fixtures/loop/nodes/a-b.json" && paths.contains "tests/fixtures/loop/nodes/a_b.json")

/-- A new scalar type or operation fails here until Rust has it. -/
def runTables : IO Unit := do
  expectEq "every scalar type of the flow language has its Rust type"
    ((Scalar.all.filter (fun s => (Emit.Rs.scalarRows.lookup s).isNone)).map (·.name)) []
  expectEq "and a literal of it" ((Scalar.all.filter (fun s => (Emit.Rs.scalarLiteral s s.fallback).isNone)).map (·.name)) []
  expectEq "every operation of the flow language has its Rust function"
    ((Op.all.filter (fun op => !Emit.Rs.ops.any (·.1 == op))).map (·.name)) []
  expectEq "and no operation has two rows" (Emit.Rs.ops.map (·.1.name)).eraseDups.length Emit.Rs.ops.length

/-- Every type and scalar, and every operation, each with its package. -/
def runShapes : IO Unit := do
  let shapes ← emitted "shapes" "examples/emitted/shapes.json" "json" "open"
  golden "shapes" shapes
  check "a flow named as a module of the runtime has its own module" ((shapes.map (·.path)).contains "src/flows/json.rs")
  check "a whole number is num-bigint's, whatever its size" (has (text shapes "src/rt.rs") "pub use num_bigint::BigInt;")
  check "a package holds no serde" (shapes.all (fun f => !has f.content "serde"))
  let ops ← emitted "ops" "examples/emitted/ops.json" "ops" "sound"
  golden "ops" ops
  check "a package with a scalar type has the scalars' fixtures and their test, and one without has neither"
    ((ops.map (·.path)).contains "tests/fixtures/scalars.json" && (ops.map (·.path)).contains "tests/scalars.rs"
      && !(shapes.map (·.path)).contains "tests/scalars.rs")
  check "ops has a fixture file for each node"
    (((← flowsOf "examples/emitted/ops.json").flatMap (fun f => f.nodes.filter (fun n => n.kind != .handoff && n.kind != .flow) |>.map (fun n => s!"tests/fixtures/{f.name}/nodes/{n.name}.json"))).all
      (ops.map (·.path)).contains)

def run : IO Unit := do
  runShapes
  runTables
  runNames
  runPackage

end Tests.RsEmit
