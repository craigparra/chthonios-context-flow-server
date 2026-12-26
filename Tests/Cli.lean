import Tests.Binding
open Tests Flow

/-! A flow as a command: what a binding's command is checked against, the module `flow emit` writes for it, and the
cases its tests are given. -/
namespace Tests.Cli
open Tests.Emit (has)
open Tests.Binding (binding profile py read text)
open Lean (Json)

def op (flow : String) (fields : List (String × Json) := []) : Json := Json.mkObj ([("flow", Json.str flow)] ++ fields)
def names (xs : List String) : Json := .arr (xs.map Json.str).toArray
def command (name : String) (o : Json) : Json := Json.mkObj [("kind", .str "command"), ("name", .str name), ("operations", .arr #[o])]

/-- The package of `flow` in `path`, bound with the commands given. -/
def emit (path flow package : String) (commands : List Json) : IO (Except String (List Emit.File)) := do
  let flows ← Tests.Review.flowsOf path
  let file ← Tests.Emit.readFile path
  pure (do
    let b ← read (binding [("binding", .str "b"), ("flow", .str flow), ("package", .str package), ("exports", .null), ("bodies", .null),
      ("interfaces", if commands.isEmpty then .null else .arr commands.toArray)]
      (profile [("provides", .null), ("bodies", .null), ("command", py "argparse" "command")]))
    Emit.package file flows flow b "sound")

def echoOp : Json := op "echo-text" [("content", .str "text"), ("plain", Json.mkObj [("Spoken", .str "text")]), ("quiet", names ["echo-words/silent"])]
def echo (o : Json := echoOp) : IO (Except String (List Emit.File)) := emit "examples/fading-echo.json" "echo-text" "fading_echo" [command "fading-echo" o]
def fields (name : String) (o : Json) : IO (Except String (List Emit.File)) := emit "Tests/data/cli-fields.json" name "fields_pkg" [command "fields" o]

def casesOf (files : List Emit.File) (path : String) : List Json :=
  (((Json.parse (text files path)).toOption.bind (fun j => (j.getObjValAs? (Array Json) "cases").toOption)).getD #[]).toList
def caseOf (files : List Emit.File) (path name : String) : Json :=
  ((casesOf files path).find? (fun c => (c.getObjValAs? String "name").toOption == some name)).getD .null
def refusalsOf (files : List Emit.File) (path : String) : List Json :=
  (((Json.parse (text files path)).toOption.bind (fun j => (j.getObjValAs? (Array Json) "refusals").toOption)).getD #[]).toList
def part (c : Json) (k : String) : Json := (c.getObjVal? k).toOption.getD .null
def word (c : Json) (k : String) : String := ((c.getObjVal? k).toOption.map Json.compress).getD "absent"
def js (x : Json) : String := x.compress

def run : IO Unit := do
  let plainFiles := (← emit "examples/fading-echo.json" "echo-text" "fading_echo" []).toOption.getD []
  let files := (← echo).toOption.getD []
  let cli := text files "src/fading_echo/cli.py"
  check "a binding with a command gives cli.py" (!cli.isEmpty)
  check "and one with none gives none" (!plainFiles.isEmpty && !plainFiles.any (fun f => has f.path "cli"))
  check "the library's files are the same bytes with a command as without"
    (plainFiles.all (fun f => ["pyproject.toml", "flow-manifest.json", "flow-directions.json"].contains f.path
      || (files.find? (·.path == f.path)).map (·.content) == some f.content))
  expectEq "a command adds its module, its cases and its tests, and nothing else"
    ((files.map (·.path)).filter (fun p => !plainFiles.any (·.path == p)))
    ["src/fading_echo/cli.py", "tests/fixtures/cli/fading-echo.json", "tests/test_cli.py"]
  for part in ["def fading_echo(argv: list[str] | None = None, stdin: BinaryIO | None = None, stdout: BinaryIO | None = None,",
      "\"--delimiter\"", "\"--separator\"", "\"--json\"", "\"--input\"", "prog=\"fading-echo\"", "echo_text.run(", "import argparse",
      "codec.INPUT_FROM_JSON[(\"echo-text\", \"split-text\")]", "{\"Spoken\": \"text\"}", "(\"echo-words\", \"silent\")"] do
    check s!"the echo's command holds {part}" (has cli part)
  check "the content field is no switch" (!has cli "\"--text\"")
  let project := text files "pyproject.toml"
  check "pyproject.toml has the script" (has project "[project.scripts]\nfading-echo = \"fading_echo.cli:fading_echo\"\n")
  check "and has none without a command" (!has (text plainFiles "pyproject.toml") "scripts")
  for f in files do
    if has f.path "src/" && !has f.path "cli.py" then
      check s!"{f.path} knows nothing of a command line" (!has f.content "argparse" && !has f.content "argv" && !has f.content "stdin")
  -- Switches by type
  let taken := (← fields "fields" (op "fields" [("content", .str "note"), ("fails", names ["Refused"]), ("plain", Json.mkObj [("Taken", .str "note")])])).toOption.getD []
  let fcli := text taken "src/fields_pkg/cli.py"
  check "a Bool is a switch and its opposite" (has fcli "\"--flag\"" && has fcli "argparse.BooleanOptionalAction")
  check "a field's switch is its words with - between" (has fcli "\"--max-lines\"" && has fcli "\"--count\"" && has fcli "\"--items\"")
  check "the failing endings are in the module" (has fcli "frozenset({\"Refused\"})")
  expectEq "a script is named after the command" (has (text taken "pyproject.toml") "fields = \"fields_pkg.cli:fields\"") true
  -- What is refused, each by name
  expectError "a field whose switch is the command's own" (← emit "Tests/data/cli-fields.json" "clash" "p" [command "c" (op "clash")]) ["json", "--json"]
  expectError "two fields with one switch" (← emit "Tests/data/cli-fields.json" "twins" "p" [command "c" (op "twins")]) ["maxLines", "max_lines", "--max-lines"]
  expectError "a Bool's opposite that is another field's switch" (← emit "Tests/data/cli-fields.json" "opposed" "p" [command "c" (op "opposed")]) ["no_flag", "--no-flag", "opposite"]
  check "two fields that are no Bool may be x and no_x" (has (text ((← emit "Tests/data/cli-fields.json" "pair" "p" [command "c" (op "pair")]).toOption.getD []) "src/p/cli.py") "\"--no-cache\"")
  -- A command named as a builtin the module uses doesn't take the builtin's place
  for builtin in ["open", "super", "getattr"] do
    let named := (← emit "Tests/data/cli-fields.json" "pair" "p" [command builtin (op "pair")]).toOption.getD []
    check s!"a command named {builtin} keeps its script and leaves the builtin"
      (has (text named "pyproject.toml") s!"{builtin} = \"p.cli:" && !has (text named "src/p/cli.py") s!"def {builtin}(")
  expectError "a flow the package doesn't hold" (← echo (op "order-total")) ["order-total", "echo-text"]
  expectError "content that the input lacks" (← echo (op "echo-text" [("content", .str "words")])) ["words", "text", "delimiter"]
  expectError "content that isn't text" (← fields "fields" (op "fields" [("content", .str "items")])) ["items", "Text"]
  expectError "content when the input is no record" (← emit "Tests/data/cli-fields.json" "bare" "p" [command "c" (op "bare" [("content", .str "t")])]) ["record"]
  expectError "a plain case that ends no run" (← echo (op "echo-text" [("plain", Json.mkObj [("Pieces", .str "words")])])) ["Pieces", "Spoken"]
  expectError "a plain field the ending lacks" (← echo (op "echo-text" [("plain", Json.mkObj [("Spoken", .str "words")])])) ["words", "Spoken", "text"]
  expectError "a plain field that isn't text" (← echo (op "echo-text" [("plain", Json.mkObj [("Spoken", .str "lines")])])) ["lines", "Text"]
  expectError "a failing ending that ends no run" (← echo (op "echo-text" [("fails", names ["Silent"])])) ["Silent", "Spoken"]
  expectError "a quiet node that isn't there" (← echo (op "echo-text" [("quiet", names ["hush"])])) ["hush", "echo-words/silent"]
  expectError "a quiet node that is no handoff" (← echo (op "echo-text" [("quiet", names ["echo-words/join"])])) ["echo-words/join", "handoff", "echo-words/silent"]
  expectError "a quiet node of a flow by its name alone, from the flow that runs it" (← echo (op "echo-text" [("quiet", names ["silent"])])) ["silent", "echo-words/silent"]
  check "a flow the bound one runs may have the command" ((← echo (op "echo-words" [("quiet", names ["Silent"])])).isOk)
  check "an input that is no record takes JSON only" ((← emit "Tests/data/cli-fields.json" "bare" "p" [command "c" (op "bare")]).isOk)

/-- The cases Lean gives a command's tests, from the flow's run fixtures. -/
def runCases : IO Unit := do
  let files := (← echo).toOption.getD []
  let path := "tests/fixtures/cli/fading-echo.json"
  expectEq "three cases for each of the echo's sixteen runs" (casesOf files path).length 48
  let quiet := caseOf files path "boundary-0-words"
  expectEq "silence after the switches: nothing, and 0" (word quiet "exit", word quiet "nothing", word quiet "args") ("0", "true", js (names ["--", ""]))
  let spoken := caseOf files path "boundary-3-switches"
  expectEq "words on stdin: the plain field, and 0" (word spoken "exit", word spoken "plain", word spoken "stdin", word spoken "args")
    ("0", js (.str "one  two three\none  two\none"), js (.str "one  two three\n"), js (names []))
  let asJson := caseOf files path "boundary-3-json"
  expectEq "the same as JSON: the rest" (word asJson "exit", word asJson "args", (part asJson "json").getObjValAs? String "case" |>.toOption, word asJson "plain")
    ("0", js (names ["--json"]), some "Spoken", "absent")
  check "a delimiter is given as one argument" ((casesOf files path).any (fun c => word c "args" == js (names ["--delimiter=a", "--", ""])))
  check "a quiet handoff is quiet as JSON too" (word (caseOf files path "boundary-0-json") "nothing" == "true")
  -- A handoff that isn't quiet, and an ending that fails
  let loud := (← echo (op "echo-text" [("content", .str "text")])).toOption.getD []
  let rested := caseOf loud path "boundary-0-switches"
  expectEq "a handoff the binding doesn't name: the rest, and 4" (word rested "exit", (part rested "json").getObjValAs? String "handedOff" |>.toOption) ("4", some "silent")
  let failing := (← echo (op "echo-text" [("content", .str "text"), ("fails", names ["Spoken"])])).toOption.getD []
  expectEq "an ending in fails: 1" (word (caseOf failing path "boundary-3-words") "exit") ("1")
  -- With no content field, the switches build the input
  let order := (← emit "examples/order.json" "order-total" "order" [command "order-total" (op "order-total")]).toOption.getD []
  let total := caseOf order "tests/fixtures/cli/order-total.json" "boundary-0-switches"
  expectEq "a list is given as JSON, and a scalar as its text"
    (word total "args", word total "stdin", word total "exit")
    (js (names ["--id=00000000-0000-0000-0000-000000000000", "--placed=1970-01-01T00:00:00Z", "--lines=[]", "--terms=0"]), "null", "4")
  check "and it has no case that gives the content" (!(casesOf order "tests/fixtures/cli/order-total.json").any (fun c =>
    ((c.getObjValAs? String "name").toOption.getD "").endsWith "-words"))
  -- An ending that means failure, in a flow the bound one runs, with a whole number as a switch
  let shapes := (← emit "examples/emitted/shapes.json" "json" "shapes" [command "deep" (op "deep" [("fails", names ["Stop"])])]).toOption.getD []
  let deep := (casesOf shapes "tests/fixtures/cli/deep.json").map (fun c => (word c "name", word c "args", word c "exit"))
  check "an ending in fails is 1, and a handoff is 4" (deep.any (fun (_, _, code) => code == "1") && deep.any (fun (_, _, code) => code == "4")
    && deep.all (fun (_, _, code) => code == "1" || code == "4"))
  check "a whole number is given as its digits" (deep.any (fun (name, args, _) => name.endsWith "-switches\"" && args.startsWith "[\"--n="))
  -- A flow that calls a provided interface has no case either: its fixtures were run with answers Lean made up
  let ops := (← emit "examples/emitted/ops.json" "ops" "ops" [command "ops" (op "ops")]).toOption.getD []
  check "a flow that calls a provided interface gives its command no case" (has (text ops "src/ops/cli.py") "def ops(" && (casesOf ops "tests/fixtures/cli/ops.json").isEmpty)
  -- A run that was given answers has no case: a command has only the body files and the package's own answers
  let corpus := (← emit "examples/corpus-check.json" "corpus-check" "corpus_check" [command "corpus-check" (op "corpus-check")]).toOption.getD []
  check "a flow that needs a body gives its command no case" (has (text corpus "src/corpus_check/cli.py") "def corpus_check("
    && (casesOf corpus "tests/fixtures/cli/corpus-check.json").isEmpty)
  -- What every command refuses, whatever its flow means: the same in every language
  let refused := (refusalsOf files "tests/fixtures/cli/fading-echo.json").map (fun c => (word c "name", word c "args", word c "stdin", word c "exit"))
  expectEq "the echo's command refuses a switch it hasn't, JSON beside words, what isn't JSON, what isn't its input, and a huge exponent"
    refused [("\"unknown-switch\"", "[\"--no-such-switch-as-this\"]", "null", "2"),
             ("\"json-beside-content\"", "[\"--json\",\"--\",\"a\"]", "\"{}\"", "2"),
             ("\"not-json\"", "[\"--json\"]", "\"{\"", "3"),
             ("\"huge-exponent\"", "[\"--json\"]", js (.str "{\"delimiter\":null,\"separator\":null,\"text\":\"\",\"x-unread\":1e2000000}"), "3"),
             ("\"not-the-input\"", "[\"--json\"]", "\"[]\"", "3")]
  check "a command with no case still has its refusals" (!(refusalsOf corpus "tests/fixtures/cli/corpus-check.json").isEmpty)
  check "Python's tests run each refusal" (has (text files "tests/test_cli.py") "def test_refusals(self)")
  check "Python's command refuses a huge exponent unread" (has (text files "src/fading_echo/cli.py") "parse_float=_bounded")
  let tests := text files "tests/test_cli.py"
  for part in ["class FadingEchoTest(", "def test_boundary_0_words(self)", "def test_help(self)", "def test_unknown_switch(self)", "io.BytesIO"] do
    check s!"the command's tests hold {part}" (has tests part)

end Tests.Cli
