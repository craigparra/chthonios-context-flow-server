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
    check "it runs the judged node's body, by its module" (script.contains "(\"check-item\", \"check-claim\"): (\"corpus_check.bodies.check_item.check_claim\", \"check_claim\")")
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
      (script.contains "  [\"check-item\", \"check-claim\", \"../src/bodies/check-item/check-claim.js\", \"checkClaim\"],")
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
    check "javascript: it breaks only the judged node's body file" (script.contains "  \"src/bodies/check-item/check-claim.js\"," && !script.contains "check-unit")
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

end Tests.Judge
