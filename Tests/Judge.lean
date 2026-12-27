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
  -- A language that doesn't carry a judged node's examples yet is refused, and writes no package that would go unjudged.
  expectError "a mutation direction of another slot" ((← corpus "examples/bindings/corpus-check.json" (withMutation "flow-bind-py:unittest")).map (·.length))
    ["mutation"]

end Tests.Judge
