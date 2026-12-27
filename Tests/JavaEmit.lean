import Tests.Harness
import Tests.Emit
import Tests.EmitRest
import Emit
import Emit.Java.Package
open Tests Flow

/-! `flow emit` for Java: the package's files, its names, and that the library imports nothing but Java's own. -/
namespace Tests.JavaEmit
open Lean (Json)
open Tests.Emit (has strOf valOf readFile loaded fnNode flowOf)
open Tests.Review (flowsOf)

/-- The binding of a checked-in Java package. -/
def bindingOf (name : String) : IO (Except String Emit.Binding) := do
  pure (Emit.Binding.read "x.json" (some (← readFile s!"examples/bindings/java/{name}.json")))

/-- A Java binding of the standard profile, for a package's name. -/
def plain (package : String) : Except String Emit.Binding :=
  Emit.Binding.read "x.json" (some (Json.mkObj [("binding", .str "b"), ("package", .str package),
    ("profile", Json.mkObj [("name", .str "java-library"),
      ("language", Json.mkObj [("term", .str "flow-bind-java:java-21"), ("slot", .str "language"), ("mode", .str "determined"),
        ("label", .str "Java 21"), ("comment", .str "Java 21.")]),
      ("component", Json.mkObj [("term", .str "flow-bind:library"), ("slot", .str "component"), ("mode", .str "determined"),
        ("label", .str "library"), ("comment", .str "A library.")])])]))

/-- The files of a flow written as text, emitted as the package `flows.demo`. -/
def emitted (src : String) (flow : String := "f") : Except String (List Emit.File) := do
  let flows ← loaded src
  Emit.package (Tests.Command.parse src) flows flow (← plain "flows.demo") "sound"

def text (files : List Emit.File) (path : String) : String := ((files.find? (·.path == path)).map (·.content)).getD ""

/-- The lines of a file that import something. -/
def imports (content : String) : List String := (content.splitOn "\n").filter (·.startsWith "import ")

/-- Whether a file is of a layer over the library: the command's, in the package's `cli`, or the API's, in its `api`. -/
def layered (path : String) : Bool := has path "/cli/" || has path "/api/"

/-- Each checked-in Java package is what `flow emit` gives for its flow and its binding in `examples/bindings/java`. -/
def goldens : List (String × String × String × String) := [
  ("fading-echo", "examples/fading-echo.json", "echo-text", "sound"), ("shapes", "examples/emitted/shapes.json", "json", "open"),
  ("corpus-check", "examples/corpus-check.json", "corpus-check", "sound"), ("ops", "examples/emitted/ops.json", "ops", "sound"),
  ("order", "examples/order.json", "order-total", "sound"), ("loan-approval", "examples/loan-approval.json", "loan-approval", "sound"),
  ("label", "examples/label.json", "label-file", "sound"), ("zones", "examples/zones.json", "zones", "sound"),
  ("zones-later", "examples/zones.json", "zones", "sound")]

/-- Calls that write or read text as the machine's default locale would. The library has none: a date in Arabic
digits isn't the flow language's text. -/
def localeSensitive : List String :=
  ["String.format(", ".formatted(", "printf(", "Formatter", "NumberFormat.", "DecimalFormat", "MessageFormat", "Collator",
   "Scanner", "DateTimeFormatter", "toUpperCase", "toLowerCase", "Locale.getDefault"]

/-- Every type of `java.lang` in Java 21. A class of the package with one of these names would take its place in every
file of the package. -/
def javaLang : List String :=
  ["AbstractMethodError", "Appendable", "ArithmeticException", "ArrayIndexOutOfBoundsException", "ArrayStoreException",
   "AssertionError", "AutoCloseable", "Boolean", "BootstrapMethodError", "Byte", "CharSequence", "Character", "Class",
   "ClassCastException", "ClassCircularityError", "ClassFormatError", "ClassLoader", "ClassNotFoundException", "ClassValue",
   "CloneNotSupportedException", "Cloneable", "Comparable", "Deprecated", "Double", "Enum",
   "EnumConstantNotPresentException", "Error", "Exception", "ExceptionInInitializerError", "Float", "FunctionalInterface",
   "IllegalAccessError", "IllegalAccessException", "IllegalArgumentException", "IllegalCallerException",
   "IllegalMonitorStateException", "IllegalStateException", "IllegalThreadStateException", "IncompatibleClassChangeError",
   "IndexOutOfBoundsException", "InheritableThreadLocal", "InstantiationError", "InstantiationException", "Integer",
   "InternalError", "InterruptedException", "Iterable", "LayerInstantiationException", "LinkageError", "Long",
   "MatchException", "Math", "Module", "ModuleLayer", "NegativeArraySizeException", "NoClassDefFoundError",
   "NoSuchFieldError", "NoSuchFieldException", "NoSuchMethodError", "NoSuchMethodException", "NullPointerException",
   "Number", "NumberFormatException", "Object", "OutOfMemoryError", "Override", "Package", "Process", "ProcessBuilder",
   "ProcessHandle", "Readable", "Record", "ReflectiveOperationException", "Runnable", "Runtime", "RuntimeException",
   "RuntimePermission", "SafeVarargs", "ScopedValue", "SecurityException", "SecurityManager", "Short",
   "StackOverflowError", "StackTraceElement", "StackWalker", "StrictMath", "String", "StringBuffer", "StringBuilder",
   "StringIndexOutOfBoundsException", "StringTemplate", "SuppressWarnings", "System", "Thread", "ThreadDeath",
   "ThreadGroup", "ThreadLocal", "Throwable", "TypeNotPresentException", "UnknownError", "UnsatisfiedLinkError",
   "UnsupportedClassVersionError", "UnsupportedOperationException", "VerifyError", "VirtualMachineError", "Void",
   "WrongThreadException"]

/-- The words of a Java file's code, without its comments. -/
def codeWords (content : String) : List String :=
  ((content.splitOn "\n").filter (fun l =>
      let t := String.ofList (l.toList.dropWhile (· == ' '))
      !(t.startsWith "//" || t.startsWith "/*" || t.startsWith "*"))).flatMap (fun l =>
    Emit.Java.wordsIn ((l.splitOn " // ").headD ""))

def runPackage : IO Unit := do
  let file ← readFile "examples/fading-echo.json"
  let echo ← flowsOf "examples/fading-echo.json"
  -- The library alone: `Tests/JavaCli.lean` and `Tests/JavaApi.lean` hold the layers over it.
  let b := (← bindingOf "fading-echo").map (fun b => { b with interfaces := [] })
  let got := b.bind (fun b => Emit.package file echo "echo-text" b "sound")
  let files := got.toOption.getD []
  check s!"the echo is emitted as Java ({match got with
    | .ok _ => ""
    | .error e => e})" got.toOption.isSome
  let main := "src/main/java/flows/fadingecho/"
  let test := "src/test/java/flows/fadingecho/"
  let fixtures := "src/test/resources/fixtures/"
  let paths := files.map (·.path)
  expectEq "the echo's package has a Maven project, a class for each flow, the codec and the runtime"
    (["pom.xml", main ++ "EchoText.java", main ++ "EchoWords.java", main ++ "Codec.java", main ++ "Exports.java",
      main ++ "runtime/Json.java", main ++ "runtime/Ops.java", main ++ "runtime/Rest.java", main ++ "runtime/Wire.java"].filter
        (fun p => !paths.contains p)) []
  expectEq "a fixture file for each node and each run, and the reads"
    ((paths.filter (·.startsWith fixtures)).map (fun p => (p.drop fixtures.length).toString))
    ["echo-text/nodes/split-text.json", "echo-text/run.json", "echo-words/nodes/fade.json", "echo-words/nodes/join.json",
     "echo-words/run.json", "reads.json"]
  expectEq "a test class for each flow, and what they share"
    ((paths.filter (·.startsWith test)).map (fun p => (p.drop test.length).toString))
    ["EchoTextTest.java", "EchoWordsTest.java", "ExportsTest.java", "Fixtures.java", "ReadsTest.java", "RuntimeTest.java"]
  check "the manifest and the directions are there, under Python's names"
    (paths.contains "flow-manifest.json" && paths.contains "flow-directions.json")
  expectEq "the files are in order of path" paths (paths.toArray.qsort (· < ·)).toList
  let manifest := (Json.parse (text files "flow-manifest.json")).toOption.getD .null
  let listed := ((manifest.getObjValAs? (Array Json) "files").toOption.getD #[]).toList.map (fun j => (strOf j "path", strOf j "sha256"))
  expectEq "the manifest lists every other file with the hash of its content" listed
    ((files.filter (·.path != "flow-manifest.json")).map (fun f => (f.path, Emit.sha256Text f.content)))
  expectEq "the manifest keeps Python's keys"
    (match manifest with
      | .obj kvs => kvs.toList.map (·.1)
      | _ => [])
    ["binding", "bindingDigest", "bodies", "bound", "cut", "digest", "files", "flow", "flows", "generated", "generator",
     "missing", "provided", "tests", "verdict"]
  expectEq "and so does flow-directions.json"
    (match (Json.parse (text files "flow-directions.json")).toOption.getD .null with
      | .obj kvs => kvs.toList.map (·.1)
      | _ => [])
    ["binding", "bodies", "digest", "generated", "profile", "provided"]
  expectEq "and says what it was made from"
    (strOf manifest "digest", strOf manifest "generator", strOf manifest "verdict", (valOf manifest "missing").compress)
    (Emit.digestOf file, Emit.version, "sound", "[]")
  expectEq "the same call gives the same files" (b.bind (fun b => Emit.package file echo "echo-text" b "sound")).toOption (some files)
  let header := Emit.Java.headerLine (Emit.digestOf file)
  check "every Java file starts with the header, which names the digest and the version"
    (files.all (fun f => !f.path.endsWith ".java" || f.once || f.content.startsWith (header ++ "\n"))
      && has header (Emit.digestOf file) && has header Emit.version)
  check "the Maven project says it is generated, and from which graph"
    (has (text files "pom.xml") s!"Generated by flow emit {Emit.version} from the graph {Emit.digestOf file}")
  check "and every JSON file says it is generated"
    (files.all (fun f => !f.path.endsWith ".json" || has f.content "\"generated\""))
  check "the project is named by the package: all but the last part is the group, and the last the artifact"
    (has (text files "pom.xml") "<groupId>flows</groupId>\n  <artifactId>fadingecho</artifactId>")
  -- The library has no dependency
  expectEq "a library file imports only Java's own and the package's"
    ((files.filter (fun f => f.path.startsWith "src/main/java/")).flatMap (fun f =>
      (imports f.content).filter (fun l => !(l.startsWith "import java." || l.startsWith "import flows.fadingecho."
        || l.startsWith "import static java." || l.startsWith "import static flows.fadingecho."))))
    []
  check "the Maven project's one dependency is JUnit, for the tests alone"
    (((text files "pom.xml").splitOn "<dependency>").length == 2 && has (text files "pom.xml") "<scope>test</scope>")
  check "nothing of the placeholder package is left" (files.all (fun f => !has f.content "flows.demo"))
  check "no file is a body, and none is made once" (files.all (fun f => !f.once && !Emit.Java.isBody f.path))
  expectEq "a body is a class in a folder of its flow under bodies, and nothing else is"
    (["src/main/java/flows/x/bodies/check/SummariseBody.java", "src/main/java/flows/x/Bodies.java",
      "src/main/java/flows/x/bodies/Check.java", "src/test/java/flows/x/bodies/check/SummariseBody.java",
      "src/main/java/flows/x/bodies/check/notes.txt"].map Emit.Java.isBody)
    [true, false, false, false, false]
  -- The generator holds its Java sources as text, and lake doesn't see a change to one.
  let mut stale : List String := []
  for (name, source) in Emit.Java.runtimeSources do
    if (← IO.FS.readFile s!"Emit/Java/runtime/{name}.java") != source then stale := stale ++ [name]
  for (name, source) in [("Fixtures", Emit.Java.fixturesSource), ("ReadsTest", Emit.Java.readsTestSource), ("ScalarsTest", Emit.Java.scalarsTestSource),
      ("RuntimeTest", Emit.Java.runtimeTestSource)] do
    if (← IO.FS.readFile s!"Emit/Java/tests/{name}.java") != source then stale := stale ++ [name]
  expectEq "the generator holds each of its Java sources as the file is now. Run tools/emit_golden_java.sh, which builds it again" stale []
  expectEq "and the runtime's folder holds no file the generator leaves out"
    ((← System.FilePath.readDir "Emit/Java/runtime").toList.map (·.fileName) |>.toArray.qsort (· < ·)).toList
    (Emit.Java.runtimeSources.map (fun (n, _) => n ++ ".java"))
  -- The code
  let words := text files (main ++ "EchoWords.java")
  check "a function node is a public static method of its flow's class"
    (has words "public final class EchoWords {" && has words "    public static Echoed fade(FadeInput input) {")
  check "a run follows the graph from the start" (has words "    public static Rest run(FadeInput input) {")
  check "a type is a record" (has (text files (main ++ "FadeInput.java")) "public record FadeInput(")
  let exports := text files (main ++ "Exports.java")
  check "one name for two flows is a method for each, told apart by the class of the input"
    (has exports "    public static Rest echo(SplitTextInput input) {\n        return EchoText.run(input);\n    }"
      && has exports "    public static Rest echo(FadeInput input) {\n        return EchoWords.run(input);\n    }")
  let inner := (b.bind (fun b => Emit.package file echo "echo-words" { b with exports := [], flow := none } "sound")).toOption.getD []
  check "a flow that runs no other is emitted alone"
    (inner.any (·.path == main ++ "EchoWords.java") && !inner.any (fun f => has f.path "EchoText"))
  for (name, path, flow, verdict) in goldens do
    let flows ← flowsOf path
    let file ← readFile path
    match (← bindingOf name).bind (fun b => Emit.package file flows flow b verdict) with
    | .ok files => do
      Tests.Emit.golden s!"java/{name}" files
      let package := (((← bindingOf name).toOption.map (·.package)).getD "")
      expectEq s!"java/{name}: a library file imports only Java's own and the package's"
        ((files.filter (fun f => f.path.startsWith "src/main/java/" && !layered f.path)).flatMap (fun f =>
          (imports f.content).filter (fun l => !(l.startsWith "import java." || l.startsWith s!"import {package}.")))) []
      check s!"java/{name}: the library never calls what would lose a scale or change a letter outside a to z"
        ((files.filter (fun f => f.path.startsWith "src/main/java/")).all (fun f =>
          !has f.content "stripTrailingZeros" && !has f.content "toUpperCase" && !has f.content "toLowerCase"))
      expectEq s!"java/{name}: nor what writes text as the machine's locale would"
        ((files.filter (fun f => f.path.startsWith "src/main/java/")).flatMap (fun f =>
          (localeSensitive.filter (has f.content)).map (fun call => s!"{f.path}: {call}"))) []
      if name == "ops" then
        check "java/ops: float.to_decimal has no answer at a scale no BigDecimal holds"
          (has (text files "src/main/java/flows/ops/Standard.java") "return Ops.rounded(new BigDecimal(x), scale, mode.tag());")
      if name == "ops" then
        let tests := text files "src/test/java/flows/ops/ProvidedTest.java"
        check "java/ops: compress.inflate is tested on streams that hold no bytes, and on what compress.deflate writes"
          (has tests "void compressInflateOfNoBytes()" && has tests "void compressGoesThereAndBack()")
        check "java/ops: a stream that is finished needs no more input"
          (has (text files "src/main/java/flows/ops/Standard.java") "if (count == 0 && !puffer.finished() && (puffer.needsInput() || puffer.needsDictionary())) {")
      expectEq s!"java/{name}: a name of java.lang that the package's sources use is kept from a flow's types"
        (((files.filter (fun f => f.path.endsWith ".java")).flatMap (fun f =>
          (codeWords f.content).filter (fun w => javaLang.contains w && !Emit.Java.javaTypes.contains w))).eraseDups) []
    | .error e => check s!"java/{name} is emitted with its binding ({e})" false

/-- Review focus 1: a name Java keeps for itself, and names that differ only in case or in a separator, each get a
legal name of their own. -/
def runNames : IO Unit := do
  expectEq "a word Java keeps gains a line after it" (["class", "record", "int", "x", "null", "_"].map Emit.Java.safe)
    ["class_", "record_", "int_", "x", "null_", "__"]
  expectEq "a class is in capitalised words, a member starts small, a constant is in capitals"
    (Emit.Java.classCase "split-text", Emit.Java.memberCase "split-text", Emit.Java.constantCase "SplitText", Emit.Java.classCase "9lives")
    ("SplitText", "splitText", "SPLIT_TEXT", "N9lives")
  expectEq "names that would meet are numbered apart" (Emit.Java.apart ["a", "b", "a", "A"] ["b"]) ["a", "b2", "a2", "A"]
  let src := "{\"flows\":[{\"name\":\"class\",\"start\":\"new\",\"types\":" ++
    (Json.str "type Object = { class: Int, new: Int, a_b: Int, aB: Int, ab: Int, hashCode: Int }\ntype String = | Int | Null { value: Object }").compress ++
    ",\"nodes\":[" ++ ",".intercalate [
      (Json.mkObj [("name", .str "new"), ("kind", .str "function"), ("in", .str "Object"), ("out", .str "| Done String | Static"),
        ("ends", .arr #[.str "Done"]), ("transform", .str "if in.class < in.new then Done(Null(in)) else Static")]).compress,
      (Json.mkObj [("name", .str "NEW-1"), ("kind", .str "function"), ("in", .str "{ static: Int }"), ("out", .str "| Done String"),
        ("ends", .arr #[.str "Done"]), ("transform", .str "let int = in.static in if int < 1 then Done(Int) else Done(Null({ value: { class: int, new: int, a_b: int, aB: int, ab: int, hashCode: int } }))")]).compress,
      (Json.mkObj [("name", .str "new_1"), ("kind", .str "handoff"), ("in", .str "{ static: Int }")]).compress] ++
    "],\"edges\":[" ++
      (Json.mkObj [("name", .str "void"), ("from", .str "new"), ("case", .str "Static"), ("to", .str "NEW-1"),
        ("bind", .str "{ static: in.ab + in.a_b + in.aB + in.hashCode }")]).compress ++ "]}]}"
  let got := emitted src "class"
  let files := got.toOption.getD []
  check s!"a flow, a node and a field named with a word Java keeps are emitted ({match got with
    | .ok _ => ""
    | .error e => e})" got.toOption.isSome
  let main := "src/main/java/flows/demo/"
  let classes := (files.filter (fun f => f.path.startsWith main && !has f.path "/runtime/")).map (fun f => (f.path.drop main.length).toString)
  check "no class takes the name of one of Java's, or of the runtime's"
    (classes.all (fun c => !["Object.java", "String.java", "Class.java", "Json.java", "Rest.java"].contains c))
  check "and no two files differ only in case, which some disks can't hold"
    ((classes.map String.toLower).eraseDups.length == classes.length)
  let record := (files.find? (fun f => has f.content "public record" && has f.content "hashCode")).map (·.content) |>.getD ""
  let components := ((record.splitOn "(").getD 1 "" |>.splitOn ")").headD "" |>.splitOn ", " |>.map (fun c => (c.splitOn " ").getLast?.getD "")
  check "fields that differ only in case or in a separator each have a name of their own"
    (components.length == 6 && components.eraseDups.length == 6)
  check "none is a word Java keeps, or a method every record has"
    (components.all (fun c => !Emit.Java.javaKeywords.contains c && !["hashCode", "equals", "toString", "getClass"].contains c))

/-- Every scalar type and every operation of the flow language has Java. -/
def runTables : IO Unit := do
  expectEq "every scalar type has a row in Java's table" ((Scalar.all.filter (fun s => (Emit.Java.scalarRow? s).isNone)).map (·.name)) []
  expectEq "and no scalar has two" (Emit.Java.scalars.map (·.scalar.name)).eraseDups.length Emit.Java.scalars.length
  expectEq "every operation has a row in Java's table" ((Op.all.filter (fun op => !Emit.Java.ops.contains op)).map (·.name)) []
  let without := Op.all.flatMap (fun op =>
    let all := Tests.EmitRest.acceptedBy op
    let lacking := all.filter (fun ts => (Emit.Java.Op.java op ts).isNone)
    if lacking.isEmpty then [] else if lacking.length == all.length then [op.name]
    else lacking.map (fun ts => s!"{op.name} ({", ".intercalate (ts.map Flow.Ty.show)})"))
  expectEq "and Java for every list of types it takes" without []

/-- What a flow doesn't compute: the interfaces it is provided with, and the bodies of its effect and relation nodes. -/
def runGiven : IO Unit := do
  let main := "src/main/java/flows/label/"
  let file ← readFile "examples/label.json"
  let flows ← flowsOf "examples/label.json"
  let b ← bindingOf "label"
  let got := b.bind (fun b => Emit.package file flows "label-file" b "sound")
  let files := got.toOption.getD []
  check s!"label is emitted as Java ({match got with
    | .ok _ => ""
    | .error e => e})" got.toOption.isSome
  let provided := text files (main ++ "Provided.java")
  let standard := text files (main ++ "Standard.java")
  let label := text files (main ++ "LabelFile.java")
  check "the interfaces a flow calls are one plain Java interface, a method each"
    (has provided "public interface Provided {" && has provided "    Bytes hashSha256(Bytes data);"
      && has provided "    boolean regexMatches(String pattern, String text);")
  check "a run takes it as a parameter, which nothing else can stand in for"
    (has label "    public static Rest run(LabelInput input, Provided provided) {")
  check "and without one a run uses Standard, the binding's choice for each"
    (has label "    public static Rest run(LabelInput input) {\n        return run(input, new Standard());\n    }")
  check "an answered interface has a default, of the JDK's own library, which a caller can replace"
    (has standard "public class Standard implements Provided {" && has standard "MessageDigest.getInstance(\"SHA-256\")"
      && has standard "    @Override\n    public Bytes hashSha256(Bytes data) {")
  let supplied := b.bind (fun b => Emit.package file flows "label-file"
    { b with profile := { b.profile with provides := [("hash.sha256", { Emit.suppliedTerm with interface := some "hash.sha256", comment := "Ask the vault." })] } } "sound")
  let lone := text (supplied.toOption.getD []) (main ++ "Standard.java")
  check "a supplied interface has no default: Standard has no answer, and says what the binding says"
    (has lone "        throw new NoAnswer(\"hash.sha256\", data);" && has lone "flow-bind:supplied: Ask the vault."
      && !has lone "MessageDigest")
  check "and flow-directions.json lists it for whoever supplies it"
    (has (text (supplied.toOption.getD []) "flow-directions.json") "\"interface\": \"hash.sha256\"")
  check "a contract is a check the tests hold a default to"
    (has (text files (main ++ "Contracts.java")) "    public static boolean keepsHashSha256(Bytes data, Bytes out) {")
  check "the library still imports only Java's own and the package's"
    ((files.filter (fun f => f.path.startsWith "src/main/java/")).all (fun f =>
      (imports f.content).all (fun l => l.startsWith "import java." || l.startsWith "import flows.label.")))
  expectError "a direction that can't answer an interface is refused, with what to use"
    (Emit.Binding.read "x.json" (some (Json.mkObj [("binding", .str "b"), ("package", .str "flows.zones"),
      ("profile", Json.mkObj [("name", .str "p"),
        ("language", Json.mkObj [("term", .str "flow-bind-java:java-21"), ("slot", .str "language"), ("mode", .str "determined"),
          ("label", .str "Java 21"), ("comment", .str "Java 21.")]),
        ("component", Json.mkObj [("term", .str "flow-bind:library"), ("slot", .str "component"), ("mode", .str "determined"),
          ("label", .str "library"), ("comment", .str "A library.")]),
        ("provides", Json.mkObj [("zone.to_instant", Json.mkObj [("term", .str "flow-bind-java:standard-library"), ("slot", .str "provides"),
          ("mode", .str "determined"), ("label", .str "standard library"), ("comment", .str "The JDK.")])])])])))
    ["zone.to_instant", "flow-bind-java:earlier-instant", "flow-bind-java:later-instant"]
  -- Bodies
  let cfile ← readFile "examples/corpus-check.json"
  let cflows ← flowsOf "examples/corpus-check.json"
  let cb ← bindingOf "corpus-check"
  let cgot := cb.bind (fun b => Emit.package cfile cflows "corpus-check" b "sound")
  let cfiles := cgot.toOption.getD []
  check s!"corpus-check is emitted as Java ({match cgot with
    | .ok _ => ""
    | .error e => e})" cgot.toOption.isSome
  let bodies := cfiles.filter (fun f => Emit.Java.isBody f.path)
  let manifest := (Json.parse (text cfiles "flow-manifest.json")).toOption.getD .null
  let listed := ((manifest.getObjValAs? (Array Json) "bodies").toOption.getD #[]).toList
  check "each effect and relation node has a body file, made once, and no other file is"
    (!bodies.isEmpty && cfiles.all (fun f => f.once == Emit.Java.isBody f.path))
  expectEq "the manifest lists each body with its flow and its node" (listed.map (fun j => strOf j "path")) (bodies.map (·.path))
  let body := (bodies.headD { path := "", content := "" }).content
  let first := listed.headD .null
  check "a body names its node and its flow, and has the node's types"
    (has body s!"node {strOf first "node"} of {strOf first "flow"}" && has body "public static Optional<")
  check "and the binding's instructed directions, in a comment"
    (((valOf first "directions").getArr?.toOption.getD #[]).toList.all (fun t => has body (t.getStr?.toOption.getD "?")))
  check "a body says it is the reader's, and not that it is generated"
    (has body "Made once by flow emit" && !has body "Change the flow or the binding, and emit again.")
  check "an unwritten body says so, as Python's does, and gives no empty answer that a run would take for none"
    (has body (s!"        throw new UnsupportedOperationException(\"{strOf first "node"} of {strOf first "flow"} has no body yet\");")
      && !has body "return Optional.empty();")
  let btests := text cfiles "src/test/java/flows/corpuscheck/BodiesTest.java"
  check "the test of an unwritten body is skipped, so a package with no bodies passes its tests"
    (has btests "} catch (UnsupportedOperationException unwritten) {" && has btests "Assumptions.assumeTrue(false, \"no body yet\");")
  check "a run doesn't catch what an unwritten body throws: it isn't a rest"
    (!has (text cfiles "src/main/java/flows/corpuscheck/CorpusCheck.java") "UnsupportedOperationException")
  let cmain := text cfiles "src/main/java/flows/corpuscheck/CorpusCheck.java"
  check "a run takes what answers the nodes, and without it the body files answer"
    (has cmain "    public interface Supplied {" && has cmain "    public static Rest run(" && has cmain "return run(input, bodies());")
  check "the tests answer from the fixtures, never from a body" (has (text cfiles "src/test/java/flows/corpuscheck/Given.java") "static CorpusCheck.Supplied corpusCheck(Json answers)")

/-- `zone.to_instant` where a local time comes twice: the direction decides, and nothing else differs. -/
def runZones : IO Unit := do
  let file ← readFile "examples/zones.json"
  let flows ← flowsOf "examples/zones.json"
  let emit := fun (name : String) => do
    pure (((← bindingOf name).bind (fun b => Emit.package file flows "zones" b "sound")).toOption.getD [])
  let earlier ← emit "zones"
  let later ← emit "zones-later"
  let main := "src/main/java/flows/zones/"
  check "without a word from the binding, the earlier instant is given"
    (has (text earlier (main ++ "Standard.java")) "wall.toInstant(offsets.get(0))")
  check "with the direction later-instant, the later" (has (text later (main ++ "Standard.java")) "wall.toInstant(offsets.get(offsets.size() - 1))")
  expectEq "the two packages differ only where the direction decides: Standard, its test, and the two records of the binding"
    ((earlier.zip later).filterMap (fun (a, b) => if a.path == b.path && a.content == b.content then none else some a.path))
    ["flow-directions.json", "flow-manifest.json", main ++ "Standard.java", "src/test/java/flows/zones/ProvidedTest.java"]
  let test := text later "src/test/java/flows/zones/ProvidedTest.java"
  check "the test holds the default to the direction" (has test "assertEquals(List.of(true), before, found.toString());"
    && has (text earlier "src/test/java/flows/zones/ProvidedTest.java") "assertEquals(List.of(false), before, found.toString());")
  expectEq "the manifest says which direction answered"
    (((Json.parse (text later "flow-manifest.json")).toOption.getD .null |> (valOf · "provided")).getArr?.toOption.getD #[] |>.toList.map (fun j => strOf j "direction"))
    ["flow-bind-java:later-instant"]

def run : IO Unit := do
  runZones
  runPackage
  runNames
  runTables
  runGiven

end Tests.JavaEmit
