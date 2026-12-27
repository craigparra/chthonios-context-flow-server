import Emit.Java.Judge
import Tests.Examples
open Tests Flow
open Lean (Json)

/-! How a package says it is tested, and the examples it carries for a judge. -/
namespace Tests.Judge

def setField (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj kvs => Json.mkObj (kvs.toList.filter (·.1 != k) ++ [(k, v)])
  | other => other

/-- The corpus check, emitted with the checked-in binding at `path`, changed by `change`. -/
def corpus (path : String) (change : Json → Json := id) : IO (Except String (List Emit.File)) := do
  let flows ← Tests.Review.flowsOf "examples/corpus-check.json"
  let file ← Tests.Emit.readFile "examples/corpus-check.json"
  let bound := change (← Tests.Emit.readFile path)
  pure (do
    let b ← Emit.Binding.read "corpus-check.json" (some bound)
    Emit.package file flows "corpus-check" b "open")

def manifestOf (files : List Emit.File) : Json :=
  ((files.find? (·.path == "flow-manifest.json")).bind (fun f => (Json.parse f.content).toOption)).getD .null

def claims : Json := Tests.Examples.examples Tests.Examples.good [("survivors", .num 2)]
def judgedBy (j : Json) : Json := setField j "judgedBy" (Json.mkObj [("check-item/check-claim", claims)])
/-- Without the examples the checked-in binding names, whatever they are. -/
def bare (j : Json) : Json := match j with
  | .obj kvs => Json.mkObj (kvs.toList.filter (·.1 != "judgedBy"))
  | other => other
def withMutation (term : String) (j : Json) : Json :=
  setField j "profile" (setField ((j.getObjVal? "profile").toOption.getD .null) "mutation" (Tests.Binding.term term "mutation" "determined"))
def withoutMutation (j : Json) : Json :=
  setField j "profile" (match (j.getObjVal? "profile").toOption.getD .null with
    | .obj kvs => Json.mkObj (kvs.toList.filter (·.1 != "mutation"))
    | other => other)

def run : IO Unit := do
  let images ← IO.FS.readFile "tools/lang-images.env"
  let image := fun (name : String) =>
    ((images.splitOn "\n").findSome? (fun l => if l.startsWith s!"{name}=" then some (l.drop (name.length + 1)).toString else none)).getD ""
  -- Every language says how its package is tested, with the image the tools here use.
  for (lang, path, var) in [("python", "examples/bindings/corpus-check.json", "PY_IMAGE"), ("javascript", "examples/bindings/js/corpus-check.json", "JS_IMAGE"),
      ("java", "examples/bindings/java/corpus-check.json", "JAVA_IMAGE"), ("rust", "examples/bindings/rs/corpus-check.json", "RS_IMAGE")] do
    match ← corpus path (fun j => withoutMutation (bare j)) with
    | .error e => check s!"{lang}: the corpus check is emitted ({e})" false
    | .ok files =>
      let tests := ((manifestOf files).getObjVal? "tests").toOption.getD .null
      check s!"{lang}: the manifest names an image" (image var != "")
      expectEq s!"{lang}: the manifest's image is the one tools/lang-images.env names" ((tests.getObjValAs? String "image").toOption.getD "") (image var)
      check s!"{lang}: the manifest gives the command that runs the generated tests, as its arguments"
        (((tests.getObjValAs? (List String) "tests").toOption.getD []).length > 0)
      check s!"{lang}: with no examples there is no examples command, no mutation and no survivors"
        ((tests.getObjVal? "examples").toOption.isNone && (tests.getObjVal? "mutation").toOption.isNone && (tests.getObjVal? "survivors").toOption.isNone)
      check s!"{lang}: with no examples the package holds no examples fixture" (!files.any (fun f => (f.path.splitOn "/").contains "examples"))
  let install := fun (path : String) => do
    pure ((← corpus path (fun j => withoutMutation (bare j))).toOption.bind (fun files =>
      (((manifestOf files).getObjVal? "tests").toOption.bind (fun t => (t.getObjValAs? (List String) "install").toOption))))
  check "a language whose packages need libraries says how they are installed, apart from the tests" (← install "examples/bindings/js/corpus-check.json").isSome
  expectEq "one whose tests need nothing more says nothing" (← install "examples/bindings/corpus-check.json") none
  -- Python, with examples
  match ← corpus "examples/bindings/corpus-check.json" (fun j => withoutMutation (judgedBy j)) with
  | .error e => check s!"the corpus check is emitted with examples ({e})" false
  | .ok files =>
    let fixture := ((files.find? (·.path == "tests/fixtures/examples/check-item/check-claim.json")).bind (fun f => (Json.parse f.content).toOption)).getD .null
    expectEq "the package holds the examples of the node, in the binding's order"
      (((fixture.getObjValAs? (List Json) "examples").toOption.getD []).map (fun x => ((x.getObjValAs? String "name").toOption.getD "", (x.getObjValAs? Bool "shown").toOption.getD true)))
      [("passed", false), ("nothing", true)]
    expectEq "the fixture names its flow and its node" ((fixture.getObjValAs? String "flow").toOption.getD "", (fixture.getObjValAs? String "node").toOption.getD "") ("check-item", "check-claim")
    check "the fixture says it is generated" (fixture.getObjVal? "generated").toOption.isSome
    expectEq "an output of null stays null" ((((fixture.getObjValAs? (List Json) "examples").toOption.getD []).map (fun x => ((x.getObjVal? "out").toOption.getD (.str "absent")).compress))[1]?) (some "null")
    let tests := ((manifestOf files).getObjVal? "tests").toOption.getD .null
    check "with examples the manifest gives the examples command" (((tests.getObjValAs? (List String) "examples").toOption.getD []).length > 0)
    expectEq "and the survivors each node's examples allow" (((tests.getObjVal? "survivors").toOption.getD .null).compress) "{\"check-item/check-claim\":2}"
    check "a profile that names no mutation direction has no mutation command" (tests.getObjVal? "mutation").toOption.isNone
    check "the manifest lists the fixture" ((((manifestOf files).getObjValAs? (List Json) "files").toOption.getD []).any
      (fun (f : Json) => (f.getObjValAs? String "path").toOption == some "tests/fixtures/examples/check-item/check-claim.json"))
  -- What a judge and a writer read of the manifest, in every language
  let secret := [Tests.Examples.case_ "seen" (Tests.Examples.idOf "shown-input") (Tests.Examples.judged "Passed") [("shown", .bool true)],
    Tests.Examples.case_ "unseen" (Tests.Examples.idOf "hidden-input") (Tests.Examples.judged "Failed")]
  for (lang, path) in [("python", "examples/bindings/corpus-check.json"), ("javascript", "examples/bindings/js/corpus-check.json"),
      ("java", "examples/bindings/java/corpus-check.json"), ("rust", "examples/bindings/rs/corpus-check.json")] do
    match ← corpus path (fun j => setField j "judgedBy" (Json.mkObj [("check-item/check-claim", Tests.Examples.examples secret)])) with
    | .error e => check s!"{lang}: the corpus check is emitted with a hidden example ({e})" false
    | .ok files =>
      check s!"{lang}: a hidden example's values are in its fixture and in no other file"
        (((files.filter (fun f => f.content.contains "hidden-input")).map (fun f => (f.path.splitOn "/").drop ((f.path.splitOn "/").length - 3))) == [["examples", "check-item", "check-claim.json"]])
      check s!"{lang}: the manifest still names it" (((files.find? (·.path == "flow-manifest.json")).map (·.content)).getD "" |>.contains "unseen")
      let bodies := ((manifestOf files).getObjValAs? (List Json) "bodies").toOption.getD []
      check s!"{lang}: the manifest holds each body as it was before it was written"
        (bodies.length == 4 && bodies.all (fun b => (files.find? (fun f => some f.path == (b.getObjValAs? String "path").toOption)).map (·.content)
          == (b.getObjValAs? String "stub").toOption))
      -- What the body's writer is told beside the stub
      let brief := ((bodies.find? (fun b => (b.getObjValAs? String "node").toOption == some "check-claim")).bind (fun b => (b.getObjVal? "brief").toOption)).getD .null
      let reads := (brief.getObjValAs? (List String) "reads").toOption.getD []
      check s!"{lang}: a body's brief names files of the package that define its types"
        (!reads.isEmpty && reads.all (fun p => files.any (·.path == p)) && ["Judged", "Unsure"].all (fun word =>
          reads.any (fun p => (((files.find? (·.path == p)).map (·.content)).getD "").contains word)))
      check s!"{lang}: and none that is a test, a fixture or another body" (reads.all (fun p => !p.contains "test" && !p.contains "bodies"))
      check s!"{lang}: it holds the flow's own examples, each with its in and its out"
        ((brief.getObjValAs? (List Json) "examples").toOption.any (fun xs => xs.all (fun x => (x.getObjVal? "in").isOk && (x.getObjVal? "out").isOk)))
      expectEq s!"{lang}: a node that ensures nothing says nothing of it" ((brief.getObjVal? "ensures").toOption.map (·.compress)) none
  -- A node that ensures something, in a flow whose nodes have it
  let shapes ← Tests.Review.flowsOf "examples/emitted/shapes.json"
  let shapesFile ← Tests.Emit.readFile "examples/emitted/shapes.json"
  let shapesBound ← Tests.Emit.readFile "examples/bindings/shapes.json"
  match (do Emit.package shapesFile shapes "json" (← Emit.Binding.read "shapes.json" (some shapesBound)) "open" : Except String (List Emit.File)) with
  | .error e => check s!"the shapes are emitted ({e})" false
  | .ok files =>
    let nodes := shapes.flatMap (fun f => (f.nodes.filter (fun n => !n.ensuresText.isEmpty)).map (fun n => (f.name, n.name, n.ensuresText)))
    let told := ((manifestOf files).getObjValAs? (List Json) "bodies").toOption.getD []
    let checked := nodes.filterMap (fun (f, n, text) => (told.find? (fun b => (b.getObjValAs? String "flow").toOption == some f && (b.getObjValAs? String "node").toOption == some n)).map
      (fun b => ((b.getObjVal? "brief").toOption.bind (fun x => (x.getObjValAs? String "ensures").toOption)) == some text))
    check "a node's ensures is in its brief as the flow says it" (!checked.isEmpty && checked.all id)
  -- Python's examples check and its mutation script
  let text := fun (files : List Emit.File) (path : String) => ((files.find? (·.path == path)).map (·.content)).getD ""
  match ← corpus "examples/bindings/corpus-check.json" (fun j => withoutMutation (bare j)) with
  | .error e => check s!"the corpus check is emitted without examples ({e})" false
  | .ok files =>
    check "a package with no examples has no examples check and no mutation script"
      (!files.any (fun f => f.path == "tests/examples.py" || f.path == "tests/mutation.py"))
  match ← corpus "examples/bindings/corpus-check.json" (fun j => withoutMutation (judgedBy j)) with
  | .error e => check s!"the corpus check is emitted with examples ({e})" false
  | .ok files =>
    let script := text files "tests/examples.py"
    check "a package with examples has the examples check" (script != "")
    check "it says it is generated" ((script.splitOn "\n").headD "" |>.startsWith "# Generated by flow emit")
    check "it runs the judged node's body, by its module" (script.contains "(\"check-item\", \"check-claim\"): (\"corpus_check.bodies.check_item.check_claim\", \"check_claim\", \"corpus_check.check_item\", \"_ensures_check_claim\", False)")
    check "and no body that has no examples" (!script.contains "check_unit")
    check "it is no test that unittest's discovery finds, so a stub fails the examples and not the gate" (!files.any (·.path == "tests/test_examples.py"))
    check "with no mutation direction there is no mutation script" (!files.any (·.path == "tests/mutation.py"))
  match ← corpus "examples/bindings/corpus-check.json" (fun j => withMutation "flow-bind-py:ast-mutation" (judgedBy j)) with
  | .error e => check s!"the corpus check is emitted with a mutation direction ({e})" false
  | .ok files =>
    let script := text files "tests/mutation.py"
    check "with a mutation direction there is the mutation script" (script != "")
    check "it breaks only the judged node's body file" (script.contains "\"src/corpus_check/bodies/check_item/check_claim.py\"" && !script.contains "check_unit")
    expectEq "and the manifest gives its command" ((((manifestOf files).getObjVal? "tests").toOption.getD .null).getObjValAs? (List String) "mutation" |>.toOption)
      (some ["python", "-I", "-B", "tests/mutation.py"])
  match ← corpus "examples/bindings/corpus-check.json" (fun j => withMutation "flow-bind-py:ast-mutation" (bare j)) with
  | .error e => check s!"the corpus check is emitted with a mutation direction and no examples ({e})" false
  | .ok files =>
    check "a mutation direction with no examples breaks nothing: no script and no command"
      (!files.any (·.path == "tests/mutation.py") && ((((manifestOf files).getObjVal? "tests").toOption.getD .null).getObjVal? "mutation").toOption.isNone)
  -- Lake doesn't see a change to a text that is read into the program, so this fails until it is built again.
  expectEq "Python's examples check is Emit/Py/runtime/examples.py as it is" Emit.Py.examplesText (← IO.FS.readFile "Emit/Py/runtime/examples.py")
  expectEq "Python's mutation script is Emit/Py/runtime/mutation.py as it is" Emit.Py.mutationText (← IO.FS.readFile "Emit/Py/runtime/mutation.py")
  -- Java's examples check and its mutation
  let javaBinding := "examples/bindings/java/corpus-check.json"
  let judge := "src/test/java/flows/corpuscheck/judge/"
  let exec := "org.codehaus.mojo:exec-maven-plugin:3.6.3"
  expectEq "java: the manifest says how what the tests need is fetched, with no test of a body deciding it"
    (← install javaBinding)
    (some ["mvn", "-q", "-B", "test", s!"{exec}:help", "-Dtest=RuntimeTest", "-Dsurefire.failIfNoSpecifiedTests=false",
      "-Dmaven.compiler.failOnError=false", "-Dmaven.test.failure.ignore=true"])
  match ← corpus javaBinding (fun j => withoutMutation (bare j)) with
  | .error e => check s!"java: the corpus check is emitted without examples ({e})" false
  | .ok files =>
    check "java: a package with no examples has no examples check and no mutation"
      (!files.any (fun f => (f.path.splitOn "/").contains "judge"))
    check "java: and its pom names no class to run" (!(text files "pom.xml").contains "exec.mainClass")
  match ← corpus javaBinding (fun j => withoutMutation (judgedBy j)) with
  | .error e => check s!"java: the corpus check is emitted with examples ({e})" false
  | .ok files =>
    let main := text files (judge ++ "ExamplesCheck.java")
    check "java: a package with examples has the examples check" (main != "")
    check "java: it says it is generated" (((main.splitOn "\n").headD "").startsWith "// Generated by flow emit")
    check "java: it runs the judged node's body, by its class, and names its file"
      (main.contains "new Examples.Judged(\"check-item\", \"check-claim\", \"src/main/java/flows/corpuscheck/bodies/checkitem/CheckClaimBody.java\""
        && main.contains "flows.corpuscheck.bodies.checkitem.CheckClaimBody.checkClaim(")
    check "java: and no body that has no examples" (!main.contains "CheckUnitBody")
    check "java: it reads and writes with the codec" (main.contains "Codec.CLAIM_VALUE.read(" && main.contains "Codec.CHECK_CLAIM_OUTPUT.write(")
    check "java: it is no test that Maven's test finds, so a stub fails the examples and not the gate"
      (!main.contains "@Test" && !files.any (fun f => f.path.endsWith "ExamplesCheckTest.java"))
    check "java: the package holds what runs the examples, and a test of how it compares"
      ((text files (judge ++ "Examples.java")).contains "package flows.corpuscheck.judge;" && (text files (judge ++ "ExamplesTest.java")) != "")
    check "java: the package holds the examples among its fixtures"
      (files.any (·.path == "src/test/resources/fixtures/examples/check-item/check-claim.json"))
    check "java: the pom names the class the examples command runs"
      ((text files "pom.xml").contains "<exec.mainClass>flows.corpuscheck.judge.ExamplesCheck</exec.mainClass>")
    expectEq "java: the manifest gives the examples command" ((((manifestOf files).getObjVal? "tests").toOption.getD .null).getObjValAs? (List String) "examples" |>.toOption)
      (some ["mvn", "-q", "-B", "test-compile", s!"{exec}:java", "-Dexec.classpathScope=test"])
    check "java: with no mutation direction nothing breaks a body" (!files.any (fun f => f.path == judge ++ "Mutation.java") && !main.contains "Mutation")
  match ← corpus javaBinding (fun j => withMutation "flow-bind-java:compiler-tree-mutation" (judgedBy j)) with
  | .error e => check s!"java: the corpus check is emitted with a mutation direction ({e})" false
  | .ok files =>
    check "java: with a mutation direction the package holds what breaks a body" ((text files (judge ++ "Mutation.java")).contains "package flows.corpuscheck.judge;")
    check "java: and the examples check runs it when asked" ((text files (judge ++ "ExamplesCheck.java")).contains "Mutation.report(Examples.only(BODIES), ExamplesCheck.class);")
    expectEq "java: and the manifest gives its command" ((((manifestOf files).getObjVal? "tests").toOption.getD .null).getObjValAs? (List String) "mutation" |>.toOption)
      (some ["mvn", "-q", "-B", "test-compile", s!"{exec}:java", "-Dexec.classpathScope=test", "-Dexec.args=mutation"])
  match ← corpus javaBinding (fun j => withMutation "flow-bind-java:compiler-tree-mutation" (bare j)) with
  | .error e => check s!"java: the corpus check is emitted with a mutation direction and no examples ({e})" false
  | .ok files =>
    check "java: a mutation direction with no examples breaks nothing: no file and no command"
      (!files.any (fun f => (f.path.splitOn "/").contains "judge") && ((((manifestOf files).getObjVal? "tests").toOption.getD .null).getObjVal? "mutation").toOption.isNone)
  expectEq "Java's examples check is Emit/Java/tests/judge/Examples.java as it is" Emit.Java.examplesSource (← IO.FS.readFile "Emit/Java/tests/judge/Examples.java")
  expectEq "Java's test of it is Emit/Java/tests/judge/ExamplesTest.java as it is" Emit.Java.examplesTestSource (← IO.FS.readFile "Emit/Java/tests/judge/ExamplesTest.java")
  expectEq "Java's mutation is Emit/Java/tests/judge/Mutation.java as it is" Emit.Java.mutationSource (← IO.FS.readFile "Emit/Java/tests/judge/Mutation.java")
  check "the corpus check's Java binding names the shared examples and Java's mutation direction"
    ((((← Tests.Emit.readFile javaBinding).getObjVal? "judgedBy").toOption.isSome)
      && ((((← Tests.Emit.readFile javaBinding).getObjVal? "profile").toOption.bind (fun p => (p.getObjVal? "mutation").toOption)).bind
        (fun m => (m.getObjValAs? String "term").toOption)) == some "flow-bind-java:compiler-tree-mutation")
  -- JavaScript's examples check and its mutation script
  let jsPath := "examples/bindings/js/corpus-check.json"
  let scriptsOf := fun (files : List Emit.File) => (((Json.parse (text files "package.json")).toOption.getD .null).getObjVal? "scripts").toOption.getD .null
  let needs := fun (files : List Emit.File) => (((Json.parse (text files "package.json")).toOption.getD .null).getObjVal? "devDependencies").toOption.getD .null
  let testsOf := fun (files : List Emit.File) => ((manifestOf files).getObjVal? "tests").toOption.getD .null
  match ← corpus jsPath (fun j => withoutMutation (bare j)) with
  | .error e => check s!"javascript: the corpus check is emitted without examples ({e})" false
  | .ok files =>
    check "javascript: a package with no examples has no examples check and no mutation script" (!files.any (fun f => f.path.startsWith "scripts/"))
    expectEq "javascript: and its package.json runs only its tests" (scriptsOf files).compress "{\"test\":\"node --test\"}"
    check "javascript: and needs nothing more installed" ((needs files).getObjVal? "acorn").toOption.isNone
  match ← corpus jsPath (fun j => withoutMutation (judgedBy j)), ← corpus "examples/bindings/corpus-check.json" (fun j => withoutMutation (judgedBy j)) with
  | .ok files, .ok python =>
    let script := text files "scripts/examples.js"
    check "javascript: a package with examples has the examples check" (script != "")
    check "javascript: it says it is generated" ((script.splitOn "\n").headD "" |>.startsWith "// Generated by flow emit")
    check "javascript: it runs the judged node's body, by its module"
      (script.contains "  [\"check-item\", \"check-claim\", \"../src/bodies/check-item/check-claim.js\", \"checkClaim\", \"../src/check-item.js\"],")
    check "javascript: and no body that has no examples" (!script.contains "check-unit")
    check "javascript: no file of the examples is where node --test looks, so a stub fails the examples and not the gate"
      (!files.any (fun f => f.path.startsWith "test/" && f.path.endsWith ".js" && (f.path.splitOn "examples").length > 1))
    expectEq "javascript: the manifest's examples command runs it" ((testsOf files).getObjValAs? (List String) "examples" |>.toOption) (some ["node", "scripts/examples.js"])
    expectEq "javascript: and package.json names it" (((scriptsOf files).getObjValAs? String "examples").toOption) (some "node scripts/examples.js")
    check "javascript: the package holds the examples as Python's does, byte for byte" (text files "test/fixtures/examples/check-item/check-claim.json" != ""
      && text files "test/fixtures/examples/check-item/check-claim.json" == text python "tests/fixtures/examples/check-item/check-claim.json")
    check "javascript: with no mutation direction there is no mutation script, and nothing more to install"
      (!files.any (·.path == "scripts/mutation.js") && ((needs files).getObjVal? "acorn").toOption.isNone && ((scriptsOf files).getObjVal? "mutation").toOption.isNone)
    check "javascript: the manifest lists the examples check" ((((manifestOf files).getObjValAs? (List Json) "files").toOption.getD []).any
      (fun (f : Json) => (f.getObjValAs? String "path").toOption == some "scripts/examples.js" && (f.getObjVal? "once").toOption.isNone))
  | _, _ => check "javascript: the corpus check is emitted with examples" false
  match ← corpus jsPath (fun j => withMutation "flow-bind-js:acorn-mutation" (judgedBy j)) with
  | .error e => check s!"javascript: the corpus check is emitted with a mutation direction ({e})" false
  | .ok files =>
    let script := text files "scripts/mutation.js"
    check "javascript: with a mutation direction there is the mutation script" (script != "")
    check "javascript: it breaks only the judged node's body file" (script.contains "  [\"check-item/check-claim\", \"src/bodies/check-item/check-claim.js\"]," && !script.contains "check-unit")
    expectEq "javascript: the manifest gives its command" ((testsOf files).getObjValAs? (List String) "mutation" |>.toOption) (some ["node", "scripts/mutation.js"])
    expectEq "javascript: package.json names it" (((scriptsOf files).getObjValAs? String "mutation").toOption) (some "node scripts/mutation.js")
    expectEq "javascript: what reads a body is installed for development only, and pinned exactly" (needs files).compress "{\"acorn\":\"8.19.2\"}"
    check "javascript: a body gains nothing to install by it"
      ((((Json.parse (text files "package.json")).toOption.getD .null).getObjVal? "dependencies").toOption.map (·.compress) == some "{\"express\":\"5.3.0\"}")
  match ← corpus jsPath (fun j => withMutation "flow-bind-js:acorn-mutation" (bare j)) with
  | .error e => check s!"javascript: the corpus check is emitted with a mutation direction and no examples ({e})" false
  | .ok files =>
    check "javascript: a mutation direction with no examples breaks nothing: no script, no command and nothing installed"
      (!files.any (·.path == "scripts/mutation.js") && ((testsOf files).getObjVal? "mutation").toOption.isNone && ((needs files).getObjVal? "acorn").toOption.isNone)
  let hono := fun (j : Json) => setField j "profile" (setField ((j.getObjVal? "profile").toOption.getD .null) "api" (Tests.Binding.term "flow-bind-js:hono" "api" "determined"))
  match ← corpus jsPath (fun j => hono (withMutation "flow-bind-js:acorn-mutation" (judgedBy j))) with
  | .error e => check s!"javascript: the corpus check is emitted with Hono and a mutation direction ({e})" false
  | .ok files =>
    expectEq "javascript: what an API's tests need installed is kept beside what reads a body" (needs files).compress "{\"@hono/node-server\":\"2.2.0\",\"acorn\":\"8.19.2\"}"
  expectError "javascript: a mutation direction of another language" ((← corpus jsPath (withMutation "flow-bind-py:ast-mutation")).map (·.length)) ["mutation"]
  expectEq "javascript: the profile of the checked-in corpus check names the mutation direction"
    ((((← Tests.Emit.readFile jsPath).getObjVal? "profile").toOption.bind (fun p => (p.getObjVal? "mutation").toOption)).bind (fun m => (m.getObjValAs? String "term").toOption))
    (some "flow-bind-js:acorn-mutation")
  -- The checked-in examples are one set, whichever language's binding names them.
  let shared ← Tests.Emit.readFile "examples/examples/check-claim.json"
  check "examples/examples/check-claim.json has eight examples, two of them shown"
    ((((shared.getObjValAs? (List Json) "cases").toOption.getD []).length == 8)
      && (((shared.getObjValAs? (List Json) "cases").toOption.getD []).filter (fun x => (x.getObjValAs? Bool "shown").toOption == some true)).length == 2)
  for path in ["examples/bindings/corpus-check.json", "examples/bindings/js/corpus-check.json", "examples/bindings/java/corpus-check.json", "examples/bindings/rs/corpus-check.json"] do
    let named := (((← Tests.Emit.readFile path).getObjVal? "judgedBy").toOption.bind (fun j => (j.getObjVal? "check-item/check-claim").toOption))
    if let some found := named then
      expectEq s!"{path} holds the shared examples as they are" found.compress shared.compress
    else check s!"{path} names the shared examples" (path != "examples/bindings/corpus-check.json")
  -- A language that doesn't carry a judged node's examples yet is refused, and writes no package that would go unjudged.
  expectError "a mutation direction of another slot" ((← corpus "examples/bindings/corpus-check.json" (withMutation "flow-bind-py:unittest")).map (·.length))
    ["mutation"]

/-- Rust's examples program and its mutation program. -/
def rust : IO Unit := do
  let path := "examples/bindings/rs/corpus-check.json"
  let text := fun (files : List Emit.File) (p : String) => ((files.find? (·.path == p)).map (·.content)).getD ""
  let tests := fun (files : List Emit.File) => ((manifestOf files).getObjVal? "tests").toOption.getD .null
  let command := fun (files : List Emit.File) (k : String) => ((tests files).getObjValAs? (List String) k).toOption
  -- What Cargo.toml says the package uses: everything from its dependencies on, without the example targets.
  let uses := fun (files : List Emit.File) => ((text files "Cargo.toml").splitOn "\n[dependencies]\n").getD 1 ""
  match ← corpus path (fun j => withoutMutation (bare j)) with
  | .error e => check s!"rust: the corpus check is emitted without examples ({e})" false
  | .ok files =>
    check "rust: a package with no examples has no examples program, no mutation program and no example target"
      (!files.any (fun f => f.path.startsWith "tests/judge/") && !(text files "Cargo.toml").contains "[[example]]")
    expectEq "rust: install fetches every crate, and the tests never reach the network" (command files "install", command files "tests")
      (some ["cargo", "fetch", "--quiet"], some ["cargo", "test", "--quiet", "--offline"])
  let plain := ((← corpus path (fun j => withoutMutation (bare j))).toOption.getD [])
  match ← corpus path (fun j => withoutMutation (judgedBy j)) with
  | .error e => check s!"rust: the corpus check is emitted with examples ({e})" false
  | .ok files =>
    let program := text files "tests/judge/examples.rs"
    check "rust: a package with examples has the examples program" (program != "")
    check "rust: it says it is generated" ((program.splitOn "\n").headD "" |>.startsWith "// Generated by flow emit")
    check "rust: it runs the judged node's body on what the codec reads, and writes its answer as the codec does"
      (program.contains "(\"check-item\", \"check-claim\", &|j| {\n            let input = <types::ClaimValue as Wire>::from_json(j)?;\n            Ok(::corpus_check::bodies::check_item::check_claim::body(&input).map_err(|fault| fault.to_string())?.map(|output| output.to_json()))\n        }, &|i, o| {")
    check "rust: and holds what it gives to the node's ensures"
      (program.contains "Ok(::corpus_check::flows::check_item::ensures_check_claim(&input, &output, &cx).unwrap_or(true))")
    check "rust: and no body that has no examples" (!program.contains "check_unit")
    check "rust: a body that panics fails its example, and the rest still run" (program.contains "std::panic::catch_unwind(")
    check "rust: the program is an example target, which cargo test builds and never runs, so a stub fails the examples and not the gate"
      ((text files "Cargo.toml").contains "\n[[example]]\nname = \"examples\"\npath = \"tests/judge/examples.rs\"\n"
        && !files.any (fun f => f.path == "tests/examples.rs" || f.path.startsWith "examples/"))
    check "rust: the package holds the examples as they are" (files.any (·.path == "tests/fixtures/examples/check-item/check-claim.json"))
    expectEq "rust: the manifest gives the examples command, which reaches no network" (command files "examples")
      (some ["cargo", "run", "--quiet", "--offline", "--example", "examples"])
    check "rust: with no mutation direction there is no mutation program, no target for one and no command"
      (!files.any (·.path == "tests/judge/mutation.rs") && !(text files "Cargo.toml").contains "name = \"mutation\"" && (command files "mutation").isNone)
    expectEq "rust: examples add no crate to the package" (uses files) (uses plain)
    check "rust: and Cargo.toml has what it uses" ((uses plain).contains "num-bigint")
    expectEq "rust: with examples, the library's files are the same bytes as without"
      ((plain.filter (fun f => f.path.startsWith "src/" && (files.find? (·.path == f.path)).map (·.content) != some f.content)).map (·.path)) []
  match ← corpus path (fun j => withMutation "flow-bind-rs:token-mutation" (judgedBy j)) with
  | .error e => check s!"rust: the corpus check is emitted with a mutation direction ({e})" false
  | .ok files =>
    let program := text files "tests/judge/mutation.rs"
    check "rust: with a mutation direction there is the mutation program" (program != "")
    check "rust: it says it is generated" ((program.splitOn "\n").headD "" |>.startsWith "// Generated by flow emit")
    check "rust: it breaks only the judged node's body file" (program.contains "\"src/bodies/check_item/check_claim.rs\"" && !program.contains "check_unit")
    check "rust: it is an example target too" ((text files "Cargo.toml").contains "\n[[example]]\nname = \"mutation\"\npath = \"tests/judge/mutation.rs\"\n")
    expectEq "rust: and the manifest gives its command" (command files "mutation") (some ["cargo", "run", "--quiet", "--offline", "--example", "mutation"])
    expectEq "rust: the mutation direction adds no crate to the package" (uses files) (uses plain)
    check "rust: the mutation program uses the standard library alone" (!program.contains "extern crate" && !program.contains "use ::" && !program.contains "use corpus_check")
  match ← corpus path (fun j => withMutation "flow-bind-rs:token-mutation" (bare j)) with
  | .error e => check s!"rust: the corpus check is emitted with a mutation direction and no examples ({e})" false
  | .ok files =>
    check "rust: a mutation direction with no examples breaks nothing: no program and no command"
      (!files.any (fun f => f.path.startsWith "tests/judge/") && (command files "mutation").isNone)
  expectError "rust: a mutation direction of another slot" ((← corpus path (withMutation "flow-bind-rs:cargo-test")).map (·.length)) ["mutation"]
  -- The checked-in binding names the shared examples and the mutation direction, and its package has both programs.
  match ← corpus path with
  | .error e => check s!"rust: the corpus check is emitted with its checked-in binding ({e})" false
  | .ok files =>
    expectEq "rust: the checked-in binding's package has eight examples for check-claim"
      ((((files.find? (·.path == "tests/fixtures/examples/check-item/check-claim.json")).bind (fun f => (Json.parse f.content).toOption)).bind
        (fun j => (j.getObjValAs? (List Json) "examples").toOption)).map (·.length)) (some 8)
    check "rust: and both programs" (files.any (·.path == "tests/judge/examples.rs") && files.any (·.path == "tests/judge/mutation.rs"))

end Tests.Judge
