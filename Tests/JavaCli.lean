import Tests.JavaEmit
import Emit.Java.Cli
open Tests Flow

/-! `flow emit` for Java, with a command: the layer's files, its switches, and that the library is as it was. -/
namespace Tests.JavaCli
open Lean (Json)
open Tests.Emit (has readFile)
open Tests.Review (flowsOf)
open Tests.JavaEmit (bindingOf text imports localeSensitive)

/-- A flow whose input has a field of each kind a switch has, and no field for plain text. -/
def switched : String :=
  Tests.Emit.flowOf [Tests.Emit.fnNode "a" "{ label: Text, loud: Bool, count: Int?, per_cent: Text }" "| Done { label: Text }" "Done({ label: in.label })"]

/-- The binding of the echo's package, with the command `name` in front of `flow`. -/
def withCommand (name flow : String) (operation : List (String × Json) := []) : IO (Except String Emit.Binding) := do
  let file ← readFile "examples/bindings/java/fading-echo.json"
  let j := file.setObjVal! "package" (.str "flows.demo")
  let j := (j.setObjVal! "exports" (.arr #[])).setObjVal! "flow" (.str flow)
  pure (Emit.Binding.read "x.json" (some (j.setObjVal! "interfaces" (.arr #[Json.mkObj [("kind", .str "command"), ("name", .str name),
    ("operations", .arr #[Json.mkObj ([("flow", .str flow)] ++ operation)])]]))))

def run : IO Unit := do
  let path := "examples/fading-echo.json"
  let file ← readFile path
  let echo ← flowsOf path
  -- The command alone: `Tests/JavaApi.lean` holds the API.
  let b := (← bindingOf "fading-echo").map (fun b => { b with interfaces := b.interfaces.filter (·.kind == "command") })
  let main := "src/main/java/flows/fadingecho/"
  let test := "src/test/java/flows/fadingecho/"
  let got := b.bind (fun b => Emit.package file echo "echo-text" b "sound")
  let files := got.toOption.getD []
  check s!"the echo is emitted with its command ({match got with | .ok _ => "" | .error e => e})" got.isOk
  let layer := [main ++ "cli/Cli.java", main ++ "cli/Invocation.java", test ++ "CliTest.java", test ++ "cli/InvocationTest.java",
    "src/test/resources/fixtures/cli/fading-echo.json"]
  expectEq "a binding with a command has the command's files and its fixture" (layer.filter (fun p => !files.any (·.path == p))) []
  let bare := (b.bind (fun b => Emit.package file echo "echo-text" { b with interfaces := [] } "sound")).toOption.getD []
  check "a binding without one has none of them" (!bare.isEmpty && !bare.any (fun f => layer.contains f.path || has f.path "/cli/"))
  expectEq "and every other file but pom.xml, the manifest and the directions is byte for byte the same with a command and without"
    ((bare.filter (fun f => !["pom.xml", "flow-manifest.json", "flow-directions.json"].contains f.path && text files f.path != f.content)).map (·.path)) []
  expectEq "the command adds only its own files" (((files.filter (fun f => !bare.any (·.path == f.path))).map (·.path)).filter (!layer.contains ·)) []
  check "picocli is in pom.xml only with a command, at its pinned version"
    (has (text files "pom.xml") s!"<artifactId>picocli</artifactId>\n      <version>{Emit.Java.picocliVersion}</version>" && !has (text bare "pom.xml") "picocli")
  expectEq "pom.xml is otherwise the same"
    ((text files "pom.xml").replace ("\n".intercalate Emit.Java.cliDependency ++ "\n") "") (text bare "pom.xml")
  let cli := text files (main ++ "cli/Cli.java")
  let invocation := text files (main ++ "cli/Invocation.java")
  check "each of the command's files says it is generated"
    (layer.all (fun p => if p.endsWith ".json" then has (text files p) "\"generated\":" else has (String.join (((text files p).splitOn "\n").take 3)) "enerated"))
  check "the command's files are in the package's cli" (has cli "package flows.fadingecho.cli;" && has invocation "package flows.fadingecho.cli;")
  expectEq "no library file imports picocli, and none is in cli"
    ((files.filter (fun f => f.path.startsWith "src/main/java/" && !has f.path "/cli/")).filter (fun f => has f.content "picocli")).length 0
  expectEq "a file of cli imports only Java's own, the package's and picocli"
    ((files.filter (fun f => f.path.startsWith "src/main/java/" && has f.path "/cli/")).flatMap (fun f => (imports f.content).filter (fun l =>
      !(l.startsWith "import java." || l.startsWith "import flows.fadingecho." || l.startsWith "import picocli.")))) []
  expectEq "nor calls what writes text as the machine's locale would"
    ((files.filter (fun f => has f.path "/cli/")).flatMap (fun f => (localeSensitive.filter (has f.content)).map (fun c => s!"{f.path}: {c}"))) []
  check "the command never ends the process but in main" (!has invocation "System.exit" && (cli.splitOn "System.exit").length == 2)
  check "the echo's switches are the input's fields, and plain text is its content"
    (has cli "@Option(names = \"--delimiter\", paramLabel = \"TEXT\"" && has cli "@Parameters(paramLabel = \"TEXT\", arity = \"0..*\""
      && has cli "@Command(name = \"fading-echo\"")
  check "the command has no switch of picocli's own" (!has cli "mixinStandardHelpOptions" && !has cli "version" && !has invocation "versionHelp")
  check "what the binding says of an ending is in the command"
    (has cli "return Map.ofEntries(Map.entry(\"Spoken\", \"text\"));" && has cli "return Set.of(List.of(\"echo-words\", \"silent\"));")
  check "the command runs the flow through the library, named in full" (has cli "return () -> flows.fadingecho.EchoText.run(input);")
  check "the test calls the command in this process, with streams of its own"
    (has (text files (test ++ "CliTest.java")) "entry.line(new ByteArrayInputStream(stdin), out, err).execute(" && !has (text files (test ++ "CliTest.java")) "System.set")
  -- The fixture is the neutral module's, whole.
  match b with
  | .ok b =>
    match Emit.Java.checkCommands b echo echo with
    | .ok [c] =>
      expectEq "the command's method is named in Java's way" c.function "fadingEcho"
      let runs := (Json.parse (text files "src/test/resources/fixtures/echo-text/run.json")).toOption.getD .null
      let held := (Json.parse (text files "src/test/resources/fixtures/cli/fading-echo.json")).toOption.getD .null
      expectEq "the fixture holds what the neutral module derives from the flow's runs"
        (held.getObjValD "cases").compress ((Emit.cliFixtures echo c (runs.setObjVal! "x-generated" .null)).getObjValD "cases").compress
      check "and it has cases" (((held.getObjValD "cases").getArr?.toOption.getD #[]).size > 10)
    | .ok cs => check s!"the echo has one command ({cs.length})" false
    | .error e => check s!"the echo's command is sound ({e})" false
  | .error e => check s!"the echo's binding is read ({e})" false
  -- Each switch is named and typed as the neutral module says.
  let flows := (Tests.Emit.loaded switched).toOption.getD []
  let sb ← withCommand "do-it" "f"
  let sgot := sb.bind (fun b => Emit.package (Tests.Command.parse switched) flows "f" b "sound")
  let sfiles := sgot.toOption.getD []
  check s!"a flow with a switch of each kind is emitted ({match sgot with | .ok _ => "" | .error e => e})" sgot.isOk
  let scli := text sfiles "src/main/java/flows/demo/cli/Cli.java"
  check "a text field is a switch that takes text" (has scli "@Option(names = \"--label\", paramLabel = \"TEXT\", description = \"the input's label.\")\n        String field0;")
  check "a Bool field is a switch that may be negated" (has scli "@Option(names = \"--loud\", negatable = true, arity = \"0\", description = \"the input's loud.\")\n        Boolean field1;")
  check "any other field is a switch that takes JSON, and an optional one needn't be given"
    (has scli "@Option(names = \"--count\", paramLabel = \"JSON\", description = \"the input's count, as JSON. It needn't be given.\")\n        String field2;")
  check "a field's name is a switch's in the neutral module's way" (has scli s!"names = \"{Emit.switchName "per_cent"}\"")
  check "a required switch is asked for, and an optional one isn't"
    (has scli "j.put(\"label\", text(\"--label\", field0, true));" && has scli "j.put(\"loud\", flag(\"--loud\", field1, true));"
      && has scli "j.put(\"count\", parsed(\"--count\", field2, false));")
  check "with no field for plain text there are no parameters" (!has scli "@Parameters")
  check "the command's class and method are named apart from Java's own" (has scli "static final class DoIt extends Invocation" && has scli "public static CommandLine doIt(")
  let pb ← withCommand "100%" "f"
  -- A command's name is a script's, so the binding refuses one with a per cent sign. A sentence picocli shows could
  -- still hold one, and picocli reads it as the start of a format.
  expectError "a command's name with a per cent sign is refused by the binding"
    (pb.bind (fun b => Emit.package (Tests.Command.parse switched) flows "f" b "sound")) ["100%"]
  expectEq "a per cent sign in a sentence picocli shows is no format to it" (Emit.Java.helpText "100% of \"f\"") "\"100%% of \\\"f\\\"\""
  expectError "a command whose plain field isn't text is refused by the neutral module"
    ((← withCommand "x" "f" [("content", .str "loud")]).bind (fun b => Emit.package (Tests.Command.parse switched) flows "f" b "sound")) ["loud"]
  -- What the package's own tests hold of a command, beside the neutral cases.
  let cliTest := text files (test ++ "CliTest.java")
  check "the echo's test refuses --json with words, an input of another type, and one with its needed field left out"
    (has cliTest "new Refusal(\"--json with other arguments\", List.of(\"--json\", \"x\"), none, 2)"
      && has cliTest "new Refusal(\"an input of another type\", List.of(\"--json\"), \"[]\".getBytes(StandardCharsets.UTF_8), 3)"
      && has cliTest "new Refusal(\"an input with a field that is needed left out\", List.of(\"--json\"), \"{}\".getBytes(StandardCharsets.UTF_8), 3)")
  let stest := text sfiles "src/test/java/flows/demo/CliTest.java"
  check "with no field for plain text, --json is refused with a switch, and a needed switch is asked for"
    (has stest "new Refusal(\"--json with other arguments\", List.of(\"--json\", \"--label\", \"x\"), none, 2)"
      && has stest "new Refusal(\"a switch that is needed, left out\", List.of(\"--loud\"), none, 2)"
      && has stest "new Refusal(\"a flag given a value\", List.of(\"--loud=true\"), none, 2)")
  check "the command's test reads the neutral refusals, and fails where there is none"
    (has cliTest "return refused(\"cli/fading-echo.json\", flows.fadingecho.cli.Cli::fadingEcho);"
      && has cliTest "file.at(\"refusals\")" && has cliTest "holds no refusal")
  check "what every command does is tested in the package's cli"
    (has (text files (test ++ "cli/InvocationTest.java")) "package flows.fadingecho.cli;")
  -- A flow with a node that has no transform: the neutral module derives no case for its command.
  let cfile ← readFile "examples/corpus-check.json"
  let corpus ← flowsOf "examples/corpus-check.json"
  let cgot := (← bindingOf "corpus-check").bind (fun b => Emit.package cfile corpus "corpus-check" b "sound")
  let ctest := text (cgot.toOption.getD []) "src/test/java/flows/corpuscheck/CliTest.java"
  check s!"the corpus check is emitted with its command ({match cgot with | .ok _ => "" | .error e => e})" (cgot.isOk && !ctest.isEmpty)
  check "a command with no case has no test of its cases, which would pass with nothing run"
    (!ctest.isEmpty && !has ctest "cases(\"cli/corpus-check.json\"")
  check "a command with no case is still held to the neutral refusals"
    (has ctest "return refused(\"cli/corpus-check.json\", flows.corpuscheck.cli.Cli::corpusCheck);")
  check "and is held to the library instead: where a run reaches a node with no body, the command says which, with exit 5"
    (has ctest "Stream<DynamicTest> corpusCheckWithoutABody()" && has ctest "assertEquals(5, done.code()")
  expectEq "the test of what every command does is held as its source file"
    (← IO.FS.readFile "Emit/Java/tests/cli/InvocationTest.java") Emit.Java.invocationTestSource
  expectEq "what every command does is held as its source file" (← IO.FS.readFile "Emit/Java/cli/Invocation.java") Emit.Java.invocationSource

end Tests.JavaCli
