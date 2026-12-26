import Emit.Command
import Emit.Java.Run
/-!
A flow as a command line.

The library works with Java's types and knows no content type. `cli/Cli.java` is the layer that does: it turns
arguments and standard input into a flow's input, runs the flow through the library, and turns how the run rested
into text and an exit code. What the graph can't say, the binding does: which field plain text fills, which field of
an ending is given as plain text, which endings mean failure, and which handoffs are a quiet success.

The arguments are read by picocli. `cli/Invocation.java` holds what every command does, and is the same in every
package. A command reaches the library through `Codec` alone, as JSON, so it names none of the package's types, and
names a flow's class in full.
-/
namespace Emit.Java
open Flow
open Lean (Json)

/-- picocli's version, which the direction `flow-bind-java:picocli` names. -/
def picocliVersion : String := "4.7.7"

/-- What every command does, whatever its flow: a class of the package's `cli`, held as its source. -/
def invocationSource : String := include_str "cli/Invocation.java"

/-- The names `Cli` has already, which a command's method can't take. -/
def cliMembers : List String := objectMethods ++ ["main"]

/-- The names `Cli.java` reads, which a command's class can't take. -/
def cliTypes : List String :=
  javaTypes ++ ["Cli", "Invocation", "FileDescriptor", "FileOutputStream", "InputStream", "OutputStream", "Supplier", "Arrays",
    "StandardCharsets", "IOException", "CommandLine", "Command", "Option", "Parameters"]

/-- The binding's commands, each with its method in `Cli`. -/
def checkCommands (b : Binding) (flows emitted : List Flow) : Except String (List Command) :=
  Emit.checkCommands (fun names => apart (names.map (fun n => safe (memberCase n))) cliMembers) b flows emitted

/-- The class of each command, inside `Cli`. -/
def commandClasses (cs : List Command) : List String := apart (cs.map (fun c => classCase c.name)) cliTypes

/-- A sentence as picocli shows it: picocli reads a `%` as the start of a format. -/
def helpText (s : String) : String := javaString (s.replace "%" "%%")

private def javaBool (b : Bool) : String := if b then "true" else "false"

/-- `Map.ofEntries(…)` of texts, each key once. -/
def javaTextMap (kvs : List (String × String)) : String :=
  let kvs := kvs.foldl (fun (acc : List (String × String)) (k, v) => if acc.any (·.1 == k) then acc else acc ++ [(k, v)]) []
  if kvs.isEmpty then "Map.of()"
  else "Map.ofEntries(" ++ ", ".intercalate (kvs.map (fun (k, v) => s!"Map.entry({javaString k}, {javaString v})")) ++ ")"

/-- `Set.of(…)` of texts, each once. -/
def javaTextSet (xs : List String) : String := "Set.of(" ++ ", ".intercalate ((sortedNames xs).map javaString) ++ ")"

/-- `Set.of(…)` of handoffs, each as its flow and its node, each once. -/
def javaQuietSet (qs : List (String × String)) : String :=
  let qs := (qs.toArray.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2))).toList.eraseDups
  "Set.of(" ++ ", ".intercalate (qs.map (fun (g, n) => s!"List.of({javaString g}, {javaString n})")) ++ ")"

/-- What reads a flow's input from its JSON and runs the flow with it, as the lines of a lambda's body. `call` is
given the variable that holds the input. -/
def readsLines (nm : Named) (start : Node) (call : String → String) : Except String (List String) := do
  pure [s!"var input = {← wireFor nm start.inTy}.read(j);", s!"return () -> {call "input"};"]

/-- One command's class, inside `Cli`. -/
def commandClass (package : String) (nm : Named) (c : Command) (cls : String) : Except String (List String) := do
  let o := c.operation
  let switches := c.switches
  let fields := (List.range switches.length).map (fun i => s!"field{i}")
  let declared := (switches.zip fields).flatMap (fun ((field, t), name) =>
    let optional := if t.optOf?.isSome then " It needn't be given." else ""
    let lead := s!"@Option(names = {javaString (switchName field)}, "
    match switchKind t with
    | .text => [lead ++ s!"paramLabel = \"TEXT\", description = {helpText s!"the input's {field}.{optional}"})", s!"String {name};", ""]
    | .json => [lead ++ s!"paramLabel = \"JSON\", description = {helpText s!"the input's {field}, as JSON.{optional}"})", s!"String {name};", ""]
    | .flag => [lead ++ s!"negatable = true, arity = \"0\", description = {helpText s!"the input's {field}.{optional}"})", s!"Boolean {name};", ""])
  let content := match o.content with
    | some field => [s!"@Parameters(paramLabel = \"TEXT\", arity = \"0..*\", description = {helpText s!"the input's {field}. Without it, standard input is read."})",
        "List<String> content;", ""]
    | none => []
  let puts := (switches.zip fields).map (fun ((field, t), name) =>
    let how := match switchKind t with
      | .text => "text"
      | .json => "parsed"
      | .flag => "flag"
    s!"j.put({javaString field}, {how}({javaString (switchName field)}, {name}, {javaBool t.optOf?.isNone}));")
    ++ (match o.content with
      | some field => [s!"j.put({javaString field}, Json.of(content(content)));"]
      | none => [])
  let switched := " || ".intercalate (fields.map (fun f => s!"{f} != null"))
  let others := (if o.content.isSome then ["content != null"] else []) ++ (if switches.isEmpty then [] else ["switched"])
  let given :=
    if !c.isRecord then ["return wholeInput();"]
    else
      -- With no content field, the switches build the input, and with none given it is read as JSON.
      let asWhole := if o.content.isSome then some "whole()" else if switches.isEmpty then none else some "whole() || !switched"
      (if switches.isEmpty then [] else [s!"boolean switched = {switched};"])
      ++ (if others.isEmpty then [] else [s!"if (whole() && ({" || ".intercalate others})) " ++ "{",
          "    throw usage(\"--json and --input take the whole input as JSON: leave out the other arguments\");", "}"])
      ++ (match asWhole with
          | none => ["return wholeInput();"]
          | some whole => [s!"if ({whole}) " ++ "{", "    return wholeInput();", "}", "Map<String, Json> j = new LinkedHashMap<>();"]
              ++ puts ++ ["return Json.object(j);"])
  let reads ← readsLines nm c.start (fun input => s!"{package}.{flowClass nm c.flow}.run({input})")
  let method := fun (head : String) (body : List String) => ["", "@Override", head ++ " {"] ++ indent body ++ ["}"]
  pure ([s!"/** The command {docText c.name}: its switches, and how they make the input of {docText c.flow.name}. */",
    s!"@Command(name = {javaString c.name}, description = {helpText s!"Runs the flow {c.flow.name}."}, sortOptions = false, sortSynopsis = false)",
    s!"static final class {cls} extends Invocation " ++ "{"]
    ++ indent (declared ++ content ++ [s!"{cls}(InputStream stdin, OutputStream stdout, OutputStream stderr) " ++ "{",
        "    super(stdin, stdout, stderr);", "}"]
      ++ method "Json given()" given
      ++ method "Supplier<Rest> reads(Json j)" reads
      ++ method "Map<String, String> plain()" [s!"return {javaTextMap o.plain};"]
      ++ method "Set<String> fails()" [s!"return {javaTextSet o.fails};"]
      ++ method "Set<List<String>> quiet()" [s!"return {javaQuietSet c.quiet};"])
    ++ ["}"])

/-- `cli/Cli.java`, after its package and imports: a method and a class for each command, and `main`. -/
def cliClass (b : Binding) (nm : Named) (cs : List Command) : Except String (List String) := do
  let classes := commandClasses cs
  let streams := "System.in, new FileOutputStream(FileDescriptor.out), new FileOutputStream(FileDescriptor.err)"
  let factories := (cs.zip classes).map (fun (c, cls) =>
    [s!"/** The command {docText c.name}, which runs {docText c.flow.name}. It reads `stdin` and writes to `stdout` and `stderr`, and `execute` gives its exit code. */",
     s!"public static CommandLine {c.function}(InputStream stdin, OutputStream stdout, OutputStream stderr) " ++ "{",
     s!"    return Invocation.commandLine(new {cls}(stdin, stdout, stderr), stdout, stderr);", "}"])
  let bodies ← (cs.zip classes).mapM (fun (c, cls) => commandClass b.package nm c cls)
  let main := match cs with
    | [c] => [s!"/** Runs the command {docText c.name} with the process's own arguments and streams, and exits with its code. */",
        "public static void main(String[] args) {", s!"    System.exit({c.function}({streams}).execute(args));", "}"]
    | _ => ["/** Runs the command the first argument names, with the arguments after it and the process's own streams, and exits with its code. */",
        "public static void main(String[] args) throws IOException {",
        "    OutputStream stdout = new FileOutputStream(FileDescriptor.out);",
        "    OutputStream stderr = new FileOutputStream(FileDescriptor.err);",
        "    CommandLine line = switch (args.length == 0 ? \"\" : args[0]) {"]
        ++ cs.map (fun c => s!"        case {javaString c.name} -> {c.function}(System.in, stdout, stderr);")
        ++ ["        default -> null;", "    };", "    if (line == null) {",
        s!"        stderr.write({javaString s!"{b.package}: the first argument names the command, one of {", ".intercalate (cs.map (·.name))}\n"}.getBytes(StandardCharsets.UTF_8));",
        "        System.exit(2);", "    }", "    System.exit(line.execute(Arrays.copyOfRange(args, 1, args.length)));", "}"]
  pure ([s!"/**", s!" * The command lines of {b.package}, as its binding gives them.", " *",
    " * <p>Only this class and `Invocation` know of arguments, streams and exit codes. Each command reads its input, runs its",
    " * flow through the library, and writes how the run rested. `Invocation` says what each exit code means.", " */",
    "public final class Cli {", "    private Cli() {}"]
    ++ ((factories ++ bodies ++ [main]).flatMap (fun block => [""] ++ indent block)) ++ ["}"])

/-- What `Cli.java` imports beside the runtime's classes and Java's collections. -/
def cliImports (b : Binding) (text : List String) : List String :=
  let words := wordsIn ("\n".intercalate text)
  (if words.contains "Codec" then [s!"{b.package}.Codec"] else [])
    ++ ["java.io.FileDescriptor", "java.io.FileOutputStream", "java.io.InputStream", "java.io.OutputStream", "java.util.function.Supplier",
        "picocli.CommandLine", "picocli.CommandLine.Command"]
    ++ (if words.contains "IOException" then ["java.io.IOException"] else [])
    ++ (if words.contains "Arrays" then ["java.util.Arrays"] else [])
    ++ (if words.contains "StandardCharsets" then ["java.nio.charset.StandardCharsets"] else [])
    ++ (if words.contains "Option" then ["picocli.CommandLine.Option"] else [])
    ++ (if words.contains "Parameters" then ["picocli.CommandLine.Parameters"] else [])

/-- What `pom.xml` gains for a command: picocli. -/
def cliDependency : List String := [
  "    <dependency>", "      <groupId>info.picocli</groupId>", "      <artifactId>picocli</artifactId>",
  s!"      <version>{picocliVersion}</version>", "    </dependency>"]

/-- The tests every command is held to, whatever its flow: what it does when it is given what it can't take. Each is
the exit code, nothing on standard output, and a sentence on standard error that is no stack trace. -/
def cliTestHelpers : String := r#"
/** What starts a command with streams of the test's own. */
interface Entry {
    CommandLine line(InputStream stdin, OutputStream stdout, OutputStream stderr);
}

/** What a command did: its exit code, and what it wrote. */
record Done(int code, byte[] out, byte[] err) {
    String said() {
        return new String(err, StandardCharsets.UTF_8);
    }
}

/** Runs a command in this process, with its arguments and with these bytes as its standard input. */
static Done call(Entry entry, List<String> args, byte[] stdin) {
    ByteArrayOutputStream out = new ByteArrayOutputStream();
    ByteArrayOutputStream err = new ByteArrayOutputStream();
    int code = entry.line(new ByteArrayInputStream(stdin), out, err).execute(args.toArray(new String[0]));
    return new Done(code, out.toByteArray(), err.toByteArray());
}

/** A command, held to the cases Lean derived from its flow's run fixtures: the arguments and standard input it is
given, the exit code it gives, and what it writes. */
static Stream<DynamicTest> cases(String path, Entry entry) {
    return Fixtures.tests(path, (file, fixture) -> {
        List<String> args = new ArrayList<>();
        for (Json arg : fixture.at("args").asList().orElseThrow()) {
            args.add(arg.asText().orElseThrow());
        }
        String stdin = fixture.at("stdin").isNull() ? "" : Fixtures.text(fixture, "stdin");
        Done done = call(entry, args, stdin.getBytes(StandardCharsets.UTF_8));
        assertEquals(fixture.at("exit").asInt().orElseThrow().intValue(), done.code(), done.said());
        if (done.code() == 0) {
            assertEquals("", done.said());
        }
        if (fixture.get("plain").isPresent()) {
            assertArrayEquals((Fixtures.text(fixture, "plain") + "\n").getBytes(StandardCharsets.UTF_8), done.out());
        } else if (fixture.get("json").isPresent()) {
            Fixtures.same(Json.parse(new String(done.out(), StandardCharsets.UTF_8)), fixture.at("json"));
        } else {
            assertEquals(0, done.out().length);
        }
    });
}

/** A command, held to what every language's command refuses: the neutral refusals of its fixture file. Each gives
the arguments and standard input, and the exit code. Nothing is written as a result, and something is said. A file
with no refusal fails: a test of none would pass with nothing run. */
static Stream<DynamicTest> refused(String path, Entry entry) {
    Json file = Fixtures.file(path);
    List<Json> refusals = file.at("refusals").asList().orElseThrow();
    assertFalse(refusals.isEmpty(), path + " holds no refusal");
    return refusals.stream().map(refusal -> DynamicTest.dynamicTest(Fixtures.text(refusal, "name"), () -> {
        List<String> args = new ArrayList<>();
        for (Json arg : refusal.at("args").asList().orElseThrow()) {
            args.add(arg.asText().orElseThrow());
        }
        String stdin = refusal.at("stdin").isNull() ? "" : Fixtures.text(refusal, "stdin");
        Done done = call(entry, args, stdin.getBytes(StandardCharsets.UTF_8));
        String where = path + ", refusal " + Fixtures.text(refusal, "name") + ": " + done.said();
        assertEquals(refusal.at("exit").asInt().orElseThrow().intValue(), done.code(), where);
        assertEquals(0, done.out().length, where);
        assertFalse(done.said().isBlank(), where);
    }));
}

/** What a command can't take: the arguments, standard input, and the exit code that says so. */
record Refusal(String name, List<String> args, byte[] stdin, int code) {}

/** A command given what it can't take: the exit code says so, nothing is written as a result, and what is wrong is
said in a sentence, never as a stack trace. */
static Stream<DynamicTest> refusals(Entry entry, Refusal... more) {
    byte[] none = new byte[0];
    return Stream.concat(Stream.of(more), Stream.of(
        new Refusal("a switch the command doesn't have", List.of("--no-such-switch-as-this"), none, 2),
        new Refusal("the command's own switches, shortened", List.of("--jso"), none, 2),
        new Refusal("a file of input that isn't there", List.of("--input", "/no/such/file/as/this"), none, 2),
        new Refusal("--input with no file", List.of("--input"), none, 2),
        new Refusal("standard input that isn't UTF-8", List.of("--json"), new byte[] {(byte) 0xff, (byte) 0xfe}, 3),
        new Refusal("standard input that isn't JSON", List.of("--json"), "{".getBytes(StandardCharsets.UTF_8), 3),
        new Refusal("standard input that holds nothing", List.of("--json"), none, 3)))
        .map(refusal -> DynamicTest.dynamicTest(refusal.name(), () -> {
            Done done = call(entry, refusal.args(), refusal.stdin());
            assertEquals(refusal.code(), done.code(), done.said());
            assertEquals(0, done.out().length);
            assertFalse(done.said().isBlank());
            assertFalse(done.said().contains("\tat "), done.said());
        }));
}

/** `--help` writes how the command is used, and nothing is wrong. */
static void helps(Entry entry) {
    Done done = call(entry, List.of("--help"), new byte[0]);
    assertEquals(0, done.code(), done.said());
    assertEquals("", done.said());
    assertTrue(new String(done.out(), StandardCharsets.UTF_8).startsWith("Usage: "));
}
"#

/-- What a command of its own can't take, beside what no command can: the whole input as JSON with other arguments,
an input of another type, a needed field left out, and a needed switch left out. Each is a `Refusal` of the test. -/
def ownRefusals (c : Command) : List String :=
  let switches := c.switches
  let given := fun (field : String) (t : Ty) => match switchKind t with
    | .text => [switchName field, "x"]
    | .json => [switchName field, "null"]
    | .flag => [switchName field]
  let args := fun (xs : List String) => "List.of(" ++ ", ".intercalate (xs.map javaString) ++ ")"
  let bytes := fun (text : String) => s!"{javaString text}.getBytes(StandardCharsets.UTF_8)"
  let needed := switches.filter (fun (_, t) => t.optOf?.isNone)
  let fields := match c.start.inTy with
    | .record fs => fs.toList
    | _ => []
  let other := match c.operation.content, switches.head? with
    | some _, _ => some ["--json", "x"]
    | none, some (field, t) => some (["--json"] ++ given field t)
    | none, none => none
  -- A needed switch is asked for when the arguments build the input: with the content's words, or with another switch.
  let left := match needed.head? with
    | none => none
    | some (r, _) => match c.operation.content, switches.find? (fun (field, _) => field != r) with
      | some _, _ => some ["x"]
      | none, some (field, t) => some (given field t)
      | none, none => none
  (if !c.isRecord then [] else
    (match other with
      | some xs => [s!"new Refusal(\"--json with other arguments\", {args xs}, none, 2)"]
      | none => [])
    ++ [s!"new Refusal(\"an input of another type\", List.of(\"--json\"), {bytes "[]"}, 3)"]
    ++ (if fields.any (fun (_, t) => t.optOf?.isNone)
        then [s!"new Refusal(\"an input with a field that is needed left out\", List.of(\"--json\"), {bytes "{}"}, 3)"] else [])
    ++ (match left with
      | some xs => [s!"new Refusal(\"a switch that is needed, left out\", {args xs}, none, 2)"]
      | none => [])
    ++ (match switches.find? (fun (_, t) => switchKind t == .flag) with
      | some (field, _) => [s!"new Refusal(\"a flag given a value\", {args [switchName field ++ "=true"]}, none, 2)"]
      | none => []))

/-- `CliTest.java`, after its package and imports: each command, held to its cases, to what it refuses, and, where
its flow has a node with no transform, to what the library does with no body written. `cased` says which commands
have a case: a test of no case would pass with nothing run. The test compares, and decides nothing. -/
def cliTestClass (b : Binding) (nm : Named) (flows : List Flow) (cls : String) (cs : List Command) (cased : List Bool) :
    Except String (List String) := do
  let taken := classMembers ++ ["call", "cases", "refusals", "refused", "helps", "Entry", "Done", "Refusal"]
  let names := apart (cs.map (·.function)) taken
  let more := apart (cs.flatMap (fun c => [c.function ++ "Refuses", c.function ++ "Helps", c.function ++ "WithoutABody",
    c.function ++ "RefusesWhatEveryCommandDoes"])) (taken ++ names)
  let mut methods : List (List String) := []
  for (((c, name), has), i) in ((cs.zip names).zip cased).zipIdx do
    let entry := s!"{b.package}.cli.Cli::{c.function}"
    let own := ownRefusals c
    if has then
      methods := methods ++ [[s!"/** The command {docText c.name}, given each run of {docText c.flow.name} that Lean's evaluator ran. */", "@TestFactory",
        s!"Stream<DynamicTest> {name}() " ++ "{", s!"    return cases({javaString s!"cli/{c.name}.json"}, {entry});", "}"]]
    methods := methods ++ [
      [s!"/** The command {docText c.name}, given what every language's command refuses. */", "@TestFactory",
        s!"Stream<DynamicTest> {more.getD (4 * i + 3) "refusesWhatEveryCommandDoes"}() " ++ "{",
        s!"    return refused({javaString s!"cli/{c.name}.json"}, {entry});", "}"],
      [s!"/** The command {docText c.name}, given what it can't take. */", "@TestFactory",
        s!"Stream<DynamicTest> {more.getD (4 * i) "refuses"}() " ++ "{"]
        ++ (if own.isEmpty then [s!"    return refusals({entry});"]
            else ["    byte[] none = new byte[0];", s!"    return refusals({entry},"]
              ++ (own.zipIdx.map (fun (r, k) => s!"        {r}{if k + 1 == own.length then ");" else ","}")))
        ++ ["}"],
      [s!"/** The command {docText c.name}, asked how it is used. */", "@Test",
        s!"void {more.getD (4 * i + 1) "helps"}() " ++ "{", s!"    helps({entry});", "}"]]
    if (flowNeeds flows c.flow).supplied then
      let wire ← wireFor nm c.start.inTy
      methods := methods ++ [[
        s!"/** The command {docText c.name}, where a run of {docText c.flow.name} reaches a node with no body: the exit code is 5, and the",
        "command names the node as the library does. A run that reaches none is skipped: its bodies are written. */", "@TestFactory",
        s!"Stream<DynamicTest> {more.getD (4 * i + 2) "withoutABody"}() " ++ "{",
        s!"    return Fixtures.tests({javaString s!"{c.flow.name}/run.json"}, (file, fixture) -> " ++ "{",
        "        String said = null;",
        "        try {",
        s!"            {b.package}.{flowClass nm c.flow}.run({wire}.read(fixture.at(\"in\")));",
        "        } catch (UnsupportedOperationException none) {",
        "            said = none.getMessage();",
        "        } catch (RuntimeException other) {",
        "            said = null;",
        "        }",
        "        Assumptions.assumeTrue(said != null && said.endsWith(\" has no body yet\"), \"every node this run reaches has a body\");",
        s!"        Done done = call({entry}, List.of(\"--json\"), fixture.at(\"in\").text().getBytes(StandardCharsets.UTF_8));",
        "        assertEquals(5, done.code(), done.said());",
        "        assertEquals(0, done.out().length);",
        s!"        assertEquals({javaString s!"{c.name}: "} + said + \"\\n\", done.said());",
        "    });", "}"]]
  let helpers := ((trimmedLines cliTestHelpers))
  pure ([s!"/** The commands of {b.package}, each held to what Lean's evaluator gives for its flow, and to what it does with arguments it can't take. */",
   s!"class {cls} " ++ "{"] ++ indent helpers ++ (methods.flatMap (fun m => [""] ++ indent m)) ++ ["}"])
where
  trimmedLines (s : String) : List String :=
    let lines := s.splitOn "\n"
    let lines := lines.dropWhile (·.isEmpty)
    (lines.reverse.dropWhile (·.isEmpty)).reverse

/-- What every command does, held with a command of the test's own: a test class of the package's `cli`, held as its
source. -/
def invocationTestSource : String := include_str "tests/cli/InvocationTest.java"

/-- What `CliTest.java` imports beside JUnit's and the runtime's. -/
def cliTestImports : List String :=
  ["java.io.ByteArrayInputStream", "java.io.ByteArrayOutputStream", "java.io.InputStream", "java.io.OutputStream",
   "java.nio.charset.StandardCharsets", "picocli.CommandLine", "static org.junit.jupiter.api.Assertions.assertArrayEquals"]

end Emit.Java
