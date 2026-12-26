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

/-- A package of ops with the binding's `provides` replaced. -/
def opsWith (provides : List (String × Emit.Term)) : IO (List Emit.File) := do
  let flows ← flowsOf "examples/emitted/ops.json"
  let file ← readFile "examples/emitted/ops.json"
  match (Emit.Binding.read "ops" (some (← readFile "examples/bindings/rs/ops.json"))).bind (fun b =>
      Emit.package file flows "ops" { b with profile := { b.profile with provides } } "sound") with
  | .ok files => pure files
  | .error e =>
    check s!"ops is emitted as Rust ({e})" false
    pure []

def manifestEntry (fs : List Emit.File) (interface : String) : Option String :=
  let manifest := (Json.parse (text fs "flow-manifest.json")).toOption.getD .null
  (((manifest.getObjValAs? (Array Json) "provided").toOption.getD #[]).toList.find? (fun e =>
    (e.getObjValAs? String "interface").toOption == some interface)).map (·.compress)

/-- Provided interfaces and bodies: what the binding's directions do to the package. -/
def runProvided : IO Unit := do
  let ops ← emitted "ops" "examples/emitted/ops.json" "ops" "sound"
  let mixed ← opsWith [("hash.sha256", Emit.suppliedTerm)]
  let provided := fun (fs : List Emit.File) => text fs "src/provided.rs"
  check "an interface a direction answers has the answer as its method's default, which a caller can replace"
    (has (provided ops) "    fn hash_sha256(&self, data: &rt::Bytes) -> Option<rt::Bytes> {\n        use sha2::Digest;")
  let zones ← emitted "zones" "examples/zones.json" "zones" "sound"
  check "and when every interface is answered, the package has Standard and a context made of it"
    (has (provided zones) "pub struct Standard;\n\nimpl Provided for Standard {}" && has (text zones "src/rest.rs") "pub fn standard() -> Context<'static>"
      && !has (provided ops) "pub struct Standard")
  check "a supplied interface is a method with no default, so whoever runs the flow must give it"
    (has (provided mixed) "    fn hash_sha256(&self, data: &rt::Bytes) -> Option<rt::Bytes>;")
  check "and the package then has no Standard, and no context without a caller's answers"
    (!has (provided mixed) "pub struct Standard" && !has (text mixed "src/rest.rs") "pub fn standard()" && !has (text mixed "src/lib.rs") "Standard")
  check "a run takes its answers as a parameter" (has (text mixed "src/flows/ops.rs") "pub fn run(input: &rt::Unit, cx: &Context) -> Result<Rest, Fault>"
    && has (text mixed "src/rest.rs") "pub fn new(provided: &'a dyn Provided, supplied: &'a dyn Supplied) -> Context<'a>")
  check "Cargo.toml names a crate only when the binding takes its direction"
    (has (text ops "Cargo.toml") "sha2 = \"=0.11.3\"" && has (text ops "Cargo.toml") "regex = \"=1.13.2\"" && has (text ops "Cargo.toml") "flate2 = \"=1.1.11\""
      && !has (text mixed "Cargo.toml") "sha2" && has (text mixed "Cargo.toml") "regex = \"=1.13.2\"")
  expectEq "the manifest says which direction answered, and what holds the answer" (manifestEntry ops "hash.sha256", manifestEntry mixed "hash.sha256")
    (some "{\"default\":\"the crate sha2\",\"direction\":\"flow-bind-rs:sha2-crate\",\"held\":\"tests/provided.rs: its type, its contract, and digests Lean computes\",\"interface\":\"hash.sha256\"}",
     some "{\"default\":null,\"direction\":\"flow-bind:supplied\",\"held\":null,\"interface\":\"hash.sha256\"}")
  check "the directions file tells whoever supplies an interface what it is told"
    (has (text mixed "flow-directions.json") "\"interface\": \"hash.sha256\"" && !has (text ops "flow-directions.json") "hash.sha256")
  check "a contract is a check, which the tests hold a default to"
    (has (provided ops) "pub fn keeps_hash_sha256(v_data: &rt::Bytes, v_out: &rt::Bytes, cx: &Context) -> Result<bool, NoAnswer>"
      && has (text ops "tests/provided.rs") "ops::provided::keeps_hash_sha256(&v_data, &result, &cx)")
  let bound ← readFile "examples/bindings/rs/ops.json"
  let withProvides := fun (i term : String) =>
    let profile := (bound.getObjVal? "profile").toOption.getD .null
    (Emit.Binding.read "x.json" (some (bound.setObjVal! "profile" (profile.setObjVal! "provides"
      (Json.mkObj [(i, Json.mkObj [("term", term), ("slot", "provides"), ("mode", "determined"), ("label", "x"), ("comment", "x")])]))))).map (·.name)
  expectError "a direction that can't answer an interface is refused, with what to use instead"
    (withProvides "hash.sha256" "flow-bind-rs:regex-crate") ["flow-bind-rs:regex-crate doesn't answer hash.sha256", "flow-bind-rs:sha2-crate", "flow-bind:supplied"]
  expectError "and so is one for an interface no direction of Rust's answers"
    (withProvides "locale.upper" "flow-bind-rs:standard-library") ["locale.upper", "Use flow-bind:supplied"]
  -- Bodies
  let corpus ← emitted "corpus-check" "examples/corpus-check.json" "corpus-check" "sound"
  let body := "src/bodies/check_item/check_claim.rs"
  check "a node with no transform has its body file, made once" ((corpus.find? (·.path == body)).map (·.once) == some true)
  check "isBody is true of the body files, and of no other"
    (corpus.all (fun f => Emit.Rs.isBody f.path == f.once) && (corpus.filter (·.once)).length == 4 && !Emit.Rs.isBody "src/bodies.rs"
      && !Emit.Rs.isBody "src/flows/check_item.rs" && !Emit.Rs.isBody "tests/bodies.rs")
  check "the body file names its node, its types and its instructed directions, in a comment"
    (has (text corpus body) "// The effect node check-claim of check-item. It takes types::ClaimValue and gives types::CheckClaimOutput."
      && has (text corpus body) "// - flow-bind-rs:no-network: The body opens no network connection"
      && has (text corpus body) "pub fn body(input: &types::ClaimValue) -> Result<Option<types::CheckClaimOutput>, Fault> {")
  check "and holds no Rust that a direction's comment gave" ((text corpus body).splitOn "\n" |>.all (fun l => l.startsWith "//" || !has l "flow-bind"))
  check "the body is what answers for its node, unless a caller answers another way"
    (has (text corpus "src/supplied.rs") "crate::bodies::check_item::check_claim::body(input)")
  check "the manifest lists the body with its directions" (has (text corpus "flow-manifest.json") "\"path\": \"src/bodies/check_item/check_claim.rs\"")
  check "the bodies have their test" ((corpus.map (·.path)).contains "tests/bodies.rs")
  golden "corpus-check" corpus
  for (name, path, flow) in [("order", "examples/order.json", "order-total"), ("loan-approval", "examples/loan-approval.json", "loan-approval"),
      ("label", "examples/label.json", "label-file")] do
    golden name (← emitted name path flow "sound")

/-- The two packages of zones: the direction decides which instant, and nothing else. -/
def runZones : IO Unit := do
  let earlier ← emitted "zones" "examples/zones.json" "zones" "sound"
  let later ← emitted "zones-later" "examples/zones.json" "zones" "sound"
  golden "zones" earlier
  golden "zones-later" later
  let provided := fun (fs : List Emit.File) => text fs "src/provided.rs"
  check "zone.to_instant gives the earlier instant when the profile names no direction"
    (has (provided earlier) "this gives the earlier." && has (provided earlier) "chrono::LocalResult::Ambiguous(earlier, later) => earlier,")
  check "the later direction gives the later"
    (has (provided later) "this gives the later." && has (provided later) "chrono::LocalResult::Ambiguous(earlier, later) => later,")
  expectEq "the manifest says which direction answered" (manifestEntry earlier "zone.to_instant", manifestEntry later "zone.to_instant")
    (some "{\"default\":\"the crate chrono-tz\",\"direction\":\"flow-bind-rs:chrono-tz-earlier-instant\",\"held\":\"tests/provided.rs: its type, and which instant a local time that comes twice gives\",\"interface\":\"zone.to_instant\"}",
     some "{\"default\":\"the crate chrono-tz\",\"direction\":\"flow-bind-rs:chrono-tz-later-instant\",\"held\":\"tests/provided.rs: its type, and which instant a local time that comes twice gives\",\"interface\":\"zone.to_instant\"}")
  check "the two packages differ only where the direction decides"
    (!earlier.isEmpty && earlier.length == later.length && (earlier.zip later).all (fun (x, y) => x.path == y.path && (x.content == y.content
      || ["src/provided.rs", "tests/provided.rs", "flow-manifest.json", "flow-directions.json"].contains x.path)))
  check "and in those, only in the lines that say which instant"
    (["src/provided.rs", "tests/provided.rs"].all (fun p =>
      let a := (text earlier p).splitOn "\n"
      let b := (text later p).splitOn "\n"
      a.length == b.length && ((a.zip b).filter (fun (x, y) => x != y)).all (fun (x, y) =>
        (has x "earlier" && has y "later") || (has x "if other != [false]" && has y "if other != [true]"))))
  check "the crates of time zones are named with exact versions"
    (has (text earlier "Cargo.toml") "chrono = \"=0.4.46\"\nchrono-tz = \"=0.10.4\"\nnum-bigint = \"=0.5.1\"\n")
  -- Lean makes the arguments, and says what it knows of each
  let fx := (Json.parse (text later "tests/fixtures/provided/zone.to_instant.json")).toOption.getD .null
  let cases := ((fx.getObjValAs? (Array Json) "cases").toOption.getD #[]).toList
  let named := fun (n : String) => ((cases.find? (fun c => (c.getObjValAs? String "name").toOption == some n)).map (·.compress)).getD ""
  expectEq "a local time that comes twice is a fixture" (named "comes-twice")
    "{\"comes\":\"twice\",\"in\":{\"date\":\"2021-11-07\",\"time\":\"01:30:00\",\"zone\":\"America/New_York\"},\"name\":\"comes-twice\"}"
  expectEq "and one that never comes" (named "comes-never")
    "{\"comes\":\"never\",\"in\":{\"date\":\"2021-03-14\",\"time\":\"02:30:00\",\"zone\":\"America/New_York\"},\"name\":\"comes-never\"}"
  expectEq "and one in UTC, whose instant Lean computes" (named "in-utc")
    "{\"comes\":\"once\",\"in\":{\"date\":\"2021-06-01\",\"time\":\"12:00:00\",\"zone\":\"UTC\"},\"name\":\"in-utc\",\"out\":\"2021-06-01T12:00:00Z\"}"
  let tests := fun (fs : List Emit.File) => text fs "tests/provided.rs"
  check "the tests hold the default to each: never, once with Lean's instant, and twice with the direction's"
    (has (tests earlier) "a local time that never comes has the instant" && has (tests earlier) "same(\"the answer\", &written, part(case, \"out\"))?"
      && has (tests earlier) "if other != [false] {" && has (tests later) "if other != [true] {")
  check "a zone the crate doesn't have gives no instant, and no failure"
    (has (provided earlier) "let found: chrono_tz::Tz = match zone.parse() {\n            Ok(found) => found,\n            Err(_) => return Some(None),")
  let bound ← readFile "examples/bindings/rs/zones.json"
  let profile := (bound.getObjVal? "profile").toOption.getD .null
  let withTerm := fun (term : String) => (Emit.Binding.read "x.json" (some (bound.setObjVal! "profile" (profile.setObjVal! "provides"
    (Json.mkObj [("zone.to_instant", Json.mkObj [("term", term), ("slot", "provides"), ("mode", "determined"), ("label", "x"), ("comment", "x")])]))))).map (·.name)
  expectError "a direction that doesn't say which instant is refused for zone.to_instant, with the two that do"
    (withTerm "flow-bind-rs:standard-library")
    ["flow-bind-rs:standard-library doesn't say which instant a local time that comes twice gives", "flow-bind-rs:chrono-tz-earlier-instant or flow-bind-rs:chrono-tz-later-instant"]

/-- A flow named `self`, with a body node named `crate` and a function node named `super`. -/
def selfish : String := (Json.mkObj [("flows", .arr #[Json.mkObj [("name", "self"), ("start", "crate"),
  ("nodes", .arr #[
    Json.mkObj [("name", "crate"), ("kind", "relation"), ("in", "{ n: Int }"), ("out", "| Picked { m: Int }"), ("ensures", "out == Picked({ m: in.n })")],
    Json.mkObj [("name", "super"), ("kind", "function"), ("in", "{ m: Int }"), ("out", "| Done"), ("ends", .arr #["Done"]), ("transform", "Done")]]),
  ("edges", .arr #[Json.mkObj [("name", "self"), ("from", "crate"), ("case", "Picked"), ("to", "super"), ("bind", "out")]])]])]).compress

/-- A package of a file's flow, with the echo's profile and a package name. -/
def emittedAs (package path flow : String) (change : Emit.Binding → Emit.Binding := id) : IO (List Emit.File) := do
  let file ← readFile path
  let flows ← flowsOf path
  let bound ← readFile "examples/bindings/rs/fading-echo.json"
  let binding := Json.mkObj [("binding", "x-rust"), ("package", package), ("profile", (bound.getObjVal? "profile").toOption.getD .null)]
  match (Emit.Binding.read "x.json" (some binding)).bind (fun b => Emit.package file flows flow (change b) "open") with
  | .ok files => pure files
  | .error e =>
    check s!"{flow} is emitted as the package {package} ({e})" false
    pure []

/-- What the review of wave 1 found. -/
def runReview : IO Unit := do
  -- A test names the crate from the root, so no module of the test's own hides it
  let label ← emitted "label" "examples/label.json" "label-file" "sound"
  let tests := label.filter (fun f => f.path.startsWith "tests/" && f.path.endsWith ".rs")
  check "every test file names its crate from the root, as ::label"
    (!tests.isEmpty && tests.all (fun f => (f.content.splitOn "label::").length == (f.content.splitOn "::label::").length)
      && tests.any (fun f => has f.content "use ::label::rt::Wire;"))
  for name in ["common", "flow", "json", "rt", "types"] do
    let fs ← emittedAs name "examples/label.json" "label-file"
    check s!"a package named {name} names its crate from the root in its tests"
      (has (text fs "tests/flow_label_file.rs") s!"use ::{name}::flows::label_file as flow;" && has (text fs "tests/common/mod.rs") s!"use ::{name}::rt::Wire;")
  -- A body that isn't written is a fault, and not "no answer"
  let corpus ← emitted "corpus-check" "examples/corpus-check.json" "corpus-check" "sound"
  let body := text corpus "src/bodies/check_item/check_claim.rs"
  check "a body that isn't written says so with a fault, and never panics"
    (has body "pub fn body(input: &types::ClaimValue) -> Result<Option<types::CheckClaimOutput>, Fault> {\n    Err(Fault::NoBody { flow: \"check-item\", node: \"check-claim\" })\n}"
      && !has body "panic!" && !has body "todo!" && !has body "unimplemented!")
  check "the fault says which body" (has (text corpus "src/rest.rs") "NoBody { flow: &'static str, node: &'static str }"
    && has (text corpus "src/rest.rs") "Fault::NoBody { flow, node } => write!(f, \"{} of {} has no body yet\", node, flow),")
  check "what answers for a node gives the body's fault on"
    (has (text corpus "src/supplied.rs") "fn check_item_check_claim(&self, input: &types::ClaimValue) -> Result<Option<types::CheckClaimOutput>, Fault> {")
  check "and a run that reaches it returns the fault"
    (has (text corpus "src/flows/check_item.rs") "let output = match cx.supplied.check_item_check_claim(&input)? {")
  check "the bodies' test passes on the stub's own fault only"
    (has (text corpus "tests/bodies.rs") "Err(Fault::NoBody { flow, node }) if flow == \"check-item\" && node == \"check-claim\" => {"
      && has (text corpus "tests/bodies.rs") "Err(fault) => return Err(fault.to_string()),")
  -- A module's name and its file's are one name
  let flows := (loaded selfish).toOption.getD []
  check "the flow named self loads" (!flows.isEmpty)
  let bound ← readFile "examples/bindings/rs/fading-echo.json"
  let binding := Json.mkObj [("binding", "self-rust"), ("package", "selfish"), ("profile", (bound.getObjVal? "profile").toOption.getD .null)]
  match (Emit.Binding.read "x.json" (some binding)).bind (fun b => Emit.package ((Json.parse selfish).toOption.getD .null) flows "self" b "open") with
  | .error e => check s!"the flow named self is emitted ({e})" false
  | .ok files =>
    let paths := files.map (·.path)
    check "a flow named self has the module self_ and the file self_.rs"
      (has (text files "src/lib.rs") "    pub mod self_;" && paths.contains "src/flows/self_.rs" && !paths.contains "src/flows/self.rs")
    check "a body node named crate has the module crate_ and the file crate_.rs"
      (has (text files "src/bodies.rs") "pub mod self_ {\n    pub mod crate_;\n}" && paths.contains "src/bodies/self_/crate_.rs"
        && has (text files "src/supplied.rs") "crate::bodies::self_::crate_::body(input)")
    check "and its fixtures keep the flow's own name" (paths.contains "tests/fixtures/self/nodes/crate.json")
    check "the body file is the one made once" (files.all (fun f => f.once == (f.path == "src/bodies/self_/crate_.rs")))
  -- Two exported names that would share a trait
  let twice ← emittedAs "twice" "examples/fading-echo.json" "echo-text" (fun b =>
    { b with exports := [{ name := "a_b", flows := ["echo-text", "echo-words"] }, { name := "a__b", flows := ["echo-words", "echo-text"] }] })
  let exports := text twice "src/exports.rs"
  check "two exported names for several flows each get a trait"
    (has exports "pub trait ABInput {" && has exports "pub trait ABInput2 {" && has exports "pub fn a__b<I: ABInput>(" && has exports "pub fn a_b<I: ABInput2>("
      && has (text twice "src/lib.rs") "pub use exports::{ABInput, ABInput2, a__b, a_b};")
  -- The tests no fixture of Lean's reaches
  let ops ← emitted "ops" "examples/emitted/ops.json" "ops" "sound"
  check "ops tests inflate at every size, the replacement's syntax and the zones' years"
    (has (text ops "tests/provided.rs") "fn compress_round_trip() {" && has (text ops "tests/provided.rs") "fn regex_replacement() {"
      && has (text ops "tests/provided.rs") "fn zone_years() {" && has (text ops "tests/provided.rs") "let local = |at: &str, zone: &str| {")
  let zones ← emitted "zones" "examples/zones.json" "zones" "sound"
  check "a package tests only the defaults it has"
    (has (text zones "tests/provided.rs") "fn zone_years() {" && !has (text zones "tests/provided.rs") "let local = |at: &str, zone: &str| {"
      && !has (text zones "tests/provided.rs") "fn compress_round_trip() {" && !has (text zones "tests/provided.rs") "fn regex_replacement() {")
  check "every package tests its runtime's JSON" ((label.map (·.path)).contains "tests/runtime.rs" && has (text label "tests/runtime.rs") "fn nesting_at_the_limit() {")
  let provided := text ops "src/provided.rs"
  check "inflate goes on while the stream is read or written, and never asks for the end in one call"
    (has provided "puffer.decompress_vec(left, &mut found, flate2::FlushDecompress::None)" && !has provided "FlushDecompress::Finish"
      && has provided "Ok(_) if puffer.total_in() > read || puffer.total_out() > written => {}")
  check "a zone's answer stops with 2099" (has provided "if date.days() >= 47_482 {\n            return None;\n        }"
    && has provided "if at.nanos() >= 47_482 * 86_400_000_000_000 {\n            return None;\n        }")

def run : IO Unit := do
  runReview
  runProvided
  runZones
  runShapes
  runTables
  runNames
  runPackage

end Tests.RsEmit
