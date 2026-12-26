import Tests.RsEmit
import Tests.Cli
open Tests Flow

/-! A flow as a command in Rust: the module `flow emit` writes for a binding's command, its binary, and its tests. -/
namespace Tests.RsCli
open Tests.Review (flowsOf)
open Tests.Emit (readFile has)
open Tests.RsEmit (text)
open Tests.Cli (op names command casesOf)
open Lean (Json)

/-- A direction of Rust's, as an exported binding gives it. -/
def rs (name slot : String) : Json := Tests.Binding.term s!"flow-bind-rs:{name}" slot "determined"

/-- The package of `flow` in `path`, bound to Rust with the interfaces given. `layers` are the profile's `command`
and `api` directions, and `provides` what answers the provided interfaces. -/
def emit (path flow package : String) (interfaces : List Json) (layers : List (String × Json) := [("command", rs "clap" "command")])
    (provides : List (String × Json) := []) : IO (Except String (List Emit.File)) := do
  let flows ← flowsOf path
  let file ← readFile path
  let profile := Json.mkObj ([("name", .str "rust-interfaces"), ("language", rs "rust-2021" "language"),
    ("component", Tests.Binding.term "flow-bind:library" "component" "determined")] ++ layers
    ++ (if provides.isEmpty then [] else [("provides", Json.mkObj provides)]))
  let binding := Json.mkObj ([("binding", .str "b"), ("flow", .str flow), ("package", .str package), ("profile", profile)]
    ++ (if interfaces.isEmpty then [] else [("interfaces", .arr interfaces.toArray)]))
  pure ((Emit.Binding.read path (some binding)).bind (fun b => Emit.package file flows flow b "sound"))

def echoOp : Json := op "echo-text" [("content", .str "text"), ("plain", Json.mkObj [("Spoken", .str "text")]), ("quiet", names ["echo-words/silent"])]
def echo (o : Json := echoOp) : IO (Except String (List Emit.File)) := emit "examples/fading-echo.json" "echo-text" "fading-echo" [command "fading-echo" o]
def fields (name : String) (o : Json) (called : String := "fields") : IO (Except String (List Emit.File)) :=
  emit "Tests/data/cli-fields.json" name "fields-pkg" [command called o]

/-- What must never be on a path a request or an argument can take. -/
def panics (content : String) : Bool :=
  has content "unsafe {" || has content "unsafe fn" || has content ".unwrap()" || has content ".expect(" || has content "panic!("
    || has content "todo!(" || has content "unimplemented!(" || has content "unreachable!("

def run : IO Unit := do
  let library := (← emit "examples/fading-echo.json" "echo-text" "fading-echo" [] []).toOption.getD []
  let unused := (← emit "examples/fading-echo.json" "echo-text" "fading-echo" []).toOption.getD []
  let files := (← echo).toOption.getD []
  let cli := text files "src/cli.rs"
  check "a binding with a command gives cli.rs" (!cli.isEmpty)
  check "and one with none gives none" (!library.isEmpty && !library.any (fun f => has f.path "cli" || has f.path "src/bin"))
  expectEq "a command adds its module, its binary, its cases and its tests, and nothing else"
    ((files.map (·.path)).filter (fun p => !library.any (·.path == p)))
    ["src/bin/fading-echo.rs", "src/cli.rs", "tests/cli.rs", "tests/fixtures/cli/fading-echo.json"]
  expectEq "the library's files are the same bytes with a command as without"
    ((library.filter (fun f => !["Cargo.toml", "src/lib.rs", "flow-manifest.json", "flow-directions.json"].contains f.path
      && (files.find? (·.path == f.path)).map (·.content) != some f.content)).map (·.path)) []
  expectEq "a profile with a command direction and no command changes no file but the two that hold the binding's digest"
    ((library.filter (fun f => (unused.find? (·.path == f.path)).map (·.content) != some f.content)).map (·.path),
     unused.length == library.length)
    (["flow-directions.json", "flow-manifest.json"], true)
  let digest := Emit.digestOf (← readFile "examples/fading-echo.json")
  for p in ["src/cli.rs", "src/bin/fading-echo.rs", "tests/cli.rs"] do
    check s!"{p} starts with the line that says it is generated" ((text files p).startsWith (Emit.Rs.headerLine digest ++ "\n"))
  expectEq "the command's cases are the ones Python's command is held to, byte for byte"
    (text files "tests/fixtures/cli/fading-echo.json" == (← IO.FS.readFile "examples/emitted/fading-echo/tests/fixtures/cli/fading-echo.json")) true
  expectEq "three cases for each of the echo's sixteen runs" (casesOf files "tests/fixtures/cli/fading-echo.json").length 48
  for part in ["pub fn fading_echo<I, T>(args: I, stdin: &mut dyn Read, stdout: &mut dyn Write, stderr: &mut dyn Write) -> i32",
      "name: \"fading-echo\"", "long: \"delimiter\", kind: Kind::Text, required: false", "long: \"separator\", kind: Kind::Text, required: false",
      "content: Some((\"text\", ", "plain: &[(\"Spoken\", \"text\")],", "fails: &[],", "quiet: &[(\"echo-words\", \"silent\")],",
      "let input = <types::SplitTextInput as Wire>::from_json(j)?;", "Ok(flows::echo_text::run(&input, &cx))", "let cx = Context::standard();",
      "use clap::{Arg, ArgAction, ArgMatches, Command};", ".disable_version_flag(true)", ".no_binary_name(true)"] do
    check s!"the echo's command holds {part}" (has cli part)
  check "the content field is no switch" (!has cli "long: \"text\"")
  check "clap's derive macro is not used" (!has cli "derive(" && !has cli "Parser")
  check "the binary only calls the command's function and exits with its code"
    (has (text files "src/bin/fading-echo.rs") "let code = ::fading_echo::cli::fading_echo(" && has (text files "src/bin/fading-echo.rs") "std::process::exit(code);")
  let cargo := text files "Cargo.toml"
  check "Cargo.toml has the binary, which needs the feature"
    (has cargo "\n[[bin]]\nname = \"fading-echo\"\npath = \"src/bin/fading-echo.rs\"\nrequired-features = [\"cli\"]\n")
  check "clap is behind the feature cli, which is on by default"
    (has cargo "\n[features]\ndefault = [\"cli\"]\ncli = [\"dep:clap\"]\n"
      && has cargo "\nclap = { version = \"=4.6.10\", optional = true, default-features = false, features = [\"error-context\", \"help\", \"std\", \"usage\"] }\n")
  check "and without a command Cargo.toml has no feature, no binary and no clap"
    (!has (text library "Cargo.toml") "features" && !has (text library "Cargo.toml") "[[bin]]" && !has (text library "Cargo.toml") "clap"
      && has (text library "Cargo.toml") "\n[dependencies]\nnum-bigint = \"=0.5.1\"\n" && (text library "Cargo.toml").endsWith "num-bigint = \"=0.5.1\"\n")
  check "the library has the module only with the feature" (has (text files "src/lib.rs") "#[cfg(feature = \"cli\")]\npub mod cli;\n"
    && !has (text library "src/lib.rs") "cli")
  for f in files do
    if f.path.startsWith "src/" && f.path != "src/cli.rs" && !f.path.startsWith "src/bin/" && f.path != "src/lib.rs" then
      check s!"{f.path} knows nothing of a command line" (!has f.content "clap" && !has f.content "crate::cli" && !has f.content "stdin")
  check "the command's module and its binary hold nothing that panics, and no serde"
    (!panics cli && !panics (text files "src/bin/fading-echo.rs") && !has cli "serde")
  let tests := text files "tests/cli.rs"
  for part in ["#![cfg(feature = \"cli\")]", "fn fading_echo_cases() {", "each(\"cli/fading-echo.json\", &|file, case| {", "fn fading_echo_arguments() {",
      "arguments(&|args, stdin, stdout, stderr| cli::fading_echo(args, stdin, stdout, stderr), &[\"--delimiter\", \"--separator\"], &[\"text\"]);"] do
    check s!"the command's tests hold {part}" (has tests part)
  check "a flow that needs nothing has no test without answers" (!has tests "without_answers")
  -- The neutral refusals: the test reads them from the command's fixture, and an empty list fails it
  check "the command's tests give each refusal Lean lists, and fail where there is none"
    (has tests "fn fading_echo_refusals() {\n    listed(\"cli/fading-echo.json\", &|args, stdin, stdout, stderr| cli::fading_echo(args, stdin, stdout, stderr));\n}"
      && has tests "let listed = part(&file, \"refusals\").as_array().cloned().unwrap_or_default();\n    assert!(!listed.is_empty(), "
      && has tests "part(case, \"exit\")")
  -- Switches by type: each is named and typed as the neutral module says
  let o := op "fields" [("content", .str "note"), ("fails", names ["Refused"]), ("plain", Json.mkObj [("Taken", .str "note")])]
  let taken := (← fields "fields" o).toOption.getD []
  let fcli := text taken "src/cli.rs"
  let flows ← flowsOf "Tests/data/cli-fields.json"
  let start : Option Node := (flows.find? (·.name == "fields")).bind (fun f => f.node? f.start)
  let inTy : Option Ty := start.map (fun n => n.inTy)
  let switches : List (String × Ty) := match inTy with
    | some (Ty.record fs) => fs.toList.filter (·.1 != "note")
    | _ => []
  expectEq "the flow of fields has four switches" (switches.map (·.1)) ["flag", "count", "items", "maxLines"]
  for (field, t) in switches do
    let kind := match Emit.switchKind t with
      | .text => "Kind::Text"
      | .json => "Kind::Json"
      | .flag => "Kind::Flag {"
    check s!"the field {field} is the switch {Emit.switchName field}, read as the neutral module says"
      (has fcli s!"field: \"{field}\", " && has fcli s!"long: \"{((Emit.switchName field).drop 2).toString}\", kind: {kind}")
  check "a Bool is a switch and its opposite" (has fcli "long: \"flag\", kind: Kind::Flag { no_id: \"no_field_0\", no_long: \"no-flag\", ")
  check "a field that needn't be given isn't required, and one that must be is"
    (has fcli "long: \"count\", kind: Kind::Json, required: false" && has fcli "long: \"max-lines\", kind: Kind::Json, required: true")
  check "the failing endings and the plain fields are in the module" (has fcli "fails: &[\"Refused\"]," && has fcli "plain: &[(\"Taken\", \"note\")],")
  check "a binary is named after the command" (has (text taken "Cargo.toml") "name = \"fields\"\npath = \"src/bin/fields.rs\"")
  check "the tests give --json one argument that gives a field: the content, or the first switch with what it takes"
    (has (text taken "tests/cli.rs") "&[\"--flag\", \"--count\", \"--items\", \"--max-lines\"], &[\"text\"]);"
      && has (text ((← fields "fields" (op "fields")).toOption.getD []) "tests/cli.rs") "\"--note\"], &[\"--flag\"]);"
      && has (text ((← fields "typed" (op "typed")).toOption.getD []) "tests/cli.rs") "&[\"--str\", \"text\"]);"
      && has (text ((← fields "bare" (op "bare") "c").toOption.getD []) "tests/cli.rs") ", &[], &[]);")
  check "what a stranger writes is held to a request's limits before it is read" (has cli "json::bounded(text).and_then(|_| json::parse(text))")
  check "help is given beside a switch the command hasn't" (has cli "Err(stop) if stop.kind() == ErrorKind::UnknownArgument && asks_help")
  -- A command's function
  for (name, function) in [("serve", "serve_2"), ("match", "match_"), ("finish", "finish_2"), ("a-b", "a_b"), ("run", "run")] do
    let named := (← fields "pair" (op "pair") name).toOption.getD []
    check s!"a command named {name} has the function {function} and the binary {name}"
      (has (text named "src/cli.rs") s!"pub fn {function}<I, T>(" && (named.map (·.path)).contains s!"src/bin/{name}.rs"
        && has (text named s!"src/bin/{name}.rs") s!"::fields_pkg::cli::{function}(")
  for folder in ["build", "deps", "examples", "incremental"] do
    expectError s!"a command named {folder}, which Cargo keeps for a folder" (← fields "pair" (op "pair") folder) [s!"the command {folder}", "Cargo", "binary"]
  let two := (← emit "Tests/data/cli-fields.json" "fields" "fields-pkg" [command "one" (op "fields"), command "two" (op "fields" [("content", .str "note")])]).toOption.getD []
  check "two commands are two functions and two binaries"
    (has (text two "src/cli.rs") "pub fn one<I, T>(" && has (text two "src/cli.rs") "pub fn two<I, T>("
      && has (text two "Cargo.toml") "name = \"one\"\npath = \"src/bin/one.rs\"" && has (text two "Cargo.toml") "name = \"two\"\npath = \"src/bin/two.rs\""
      && (two.map (·.path)).contains "tests/fixtures/cli/one.json" && (two.map (·.path)).contains "tests/fixtures/cli/two.json")
  -- What the neutral module refuses is refused here too, by name
  expectError "a command with no command direction" (← emit "examples/fading-echo.json" "echo-text" "fading-echo" [command "fading-echo" echoOp] [])
    ["the command fading-echo", "no command direction"]
  expectError "a field whose switch is the command's own" (← fields "clash" (op "clash") "c") ["json", "--json"]
  expectError "two fields with one switch" (← fields "twins" (op "twins") "c") ["maxLines", "max_lines", "--max-lines"]
  expectError "a Bool's opposite that is another field's switch" (← fields "opposed" (op "opposed") "c") ["no_flag", "--no-flag", "opposite"]
  expectError "a flow the package doesn't hold" (← echo (op "order-total")) ["order-total", "echo-text"]
  expectError "content that isn't text" (← fields "fields" (op "fields" [("content", .str "items")])) ["items", "Text"]
  expectError "a quiet node that is no handoff" (← echo (op "echo-text" [("quiet", names ["echo-words/join"])])) ["echo-words/join", "handoff"]
  check "an input that is no record takes JSON only" (has (text ((← fields "bare" (op "bare") "c").toOption.getD []) "src/cli.rs") "record: false,")
  -- What a command runs with
  let ops := (← emit "examples/emitted/ops.json" "ops" "ops" [command "ops" (op "ops")]).toOption.getD []
  check "a package with a supplied interface gives its command no answer for it, and the library's for the rest"
    (has (text ops "src/cli.rs") "struct Unanswered;" && has (text ops "src/cli.rs") "let cx = Context::with(&Unanswered);"
      && has (text ops "src/cli.rs") "    fn locale_upper(&self, text: &String, locale: &String) -> Option<String> {\n        None\n    }"
      && !has (text ops "src/cli.rs") "fn hash_sha256" && !has cli "Unanswered")
  check "a flow that calls a provided interface gives its command no case, and a test without answers"
    ((casesOf ops "tests/fixtures/cli/ops.json").isEmpty && has (text ops "tests/cli.rs") "fn ops_without_answers() {"
      && has (text ops "tests/cli.rs") "each(\"ops/run.json\", &|file, case| {\n        unanswered(\"ops\", &|args, stdin, stdout, stderr| cli::ops(args, stdin, stdout, stderr), case, &|j| {"
      && has (text ops "tests/cli.rs") "Ok(flows::ops::run(&input, &Context::with(&common::Defaults)))")
  let corpus := (← emit "examples/corpus-check.json" "corpus-check" "corpus-check" [command "corpus-check" (op "corpus-check")]).toOption.getD []
  check "a flow that needs a body gives its command no case, and a test without answers"
    (has (text corpus "src/cli.rs") "pub fn corpus_check<I, T>(" && (casesOf corpus "tests/fixtures/cli/corpus-check.json").isEmpty
      && has (text corpus "tests/cli.rs") "fn corpus_check_without_answers() {")

end Tests.RsCli
