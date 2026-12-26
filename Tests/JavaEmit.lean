import Tests.Harness
import Tests.Emit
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

/-- Each checked-in Java package is what `flow emit` gives for its flow and its binding in `examples/bindings/java`. -/
def goldens : List (String × String × String × String) := [
  ("fading-echo", "examples/fading-echo.json", "echo-text", "sound")]

def runPackage : IO Unit := do
  let file ← readFile "examples/fading-echo.json"
  let echo ← flowsOf "examples/fading-echo.json"
  let b ← bindingOf "fading-echo"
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
    ["EchoTextTest.java", "EchoWordsTest.java", "ExportsTest.java", "Fixtures.java", "ReadsTest.java"]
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
     "missing", "provided", "verdict"]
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
    (files.all (fun f => !f.path.endsWith ".java" || f.content.startsWith (header ++ "\n"))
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
  for (name, source) in [("Fixtures", Emit.Java.fixturesSource), ("ReadsTest", Emit.Java.readsTestSource), ("ScalarsTest", Emit.Java.scalarsTestSource)] do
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
  expectError "a binding with a Java profile has no interfaces yet"
    (b.bind (fun b => Emit.package file echo "echo-text" { b with interfaces := [{ kind := "command", name := "echo", operations := [] }] } "sound")) ["interfaces", "library"]
  for (name, path, flow, verdict) in goldens do
    let flows ← flowsOf path
    let file ← readFile path
    match (← bindingOf name).bind (fun b => Emit.package file flows flow b verdict) with
    | .ok files => Tests.Emit.golden s!"java/{name}" files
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

def run : IO Unit := do
  runPackage
  runNames

end Tests.JavaEmit
