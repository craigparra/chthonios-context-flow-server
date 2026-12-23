import Tests.Harness
import Tests.Review
import Flow.Obligations
open Tests Flow

/-! An obligation's goal: the data a proof is about, taken from the flow. -/
namespace Tests.Goal
open Tests.Review (flowsOf)

def obligationsOf (path flow : String) : IO (List Obligation) := do
  let flows ← flowsOf path
  match findFlow flows flow with
  | some f => return obligations f 3 10000
  | none =>
    check s!"{path} has the flow {flow}" false
    return []

def exprOf (text : String) : Expr := (parseExpr text).toOption.getD (.lit (.bool false))

/-- The search's counterexample, read back as values, fails the goal. -/
def refutes (path flow id : String) : IO Unit := do
  let flows ← flowsOf path
  let obs ← obligationsOf path flow
  match obs.find? (·.id == id), (findFlow flows flow).bind (fun f => f.node? ((id.splitOn ":").getD 1 "")) with
  | some o, some n =>
    match o.status with
    | .refuted j =>
      let i := (j.getObjVal? "in").bind (Value.fromJson n.inTy)
      let out := (j.getObjVal? "out").bind (Value.fromJson (.union n.outW))
      match i, out with
      | .ok i, .ok out => expectEq s!"{path}: the counterexample of {id} fails its goal" (o.goal.fails World.none i out) (some true)
      | _, _ => check s!"{path}: the counterexample of {id} reads back" false
    | _ => check s!"{path}: {id} is refuted" false
  | _, _ => check s!"{path}: has {id}" false

def run : IO Unit := do
  let obs ← obligationsOf "examples/corpus-check.json" "corpus-check"
  let summary := Ty.recordOf [("name", .text)]
  let out := Fields.ofList [("Summary", Ty.recordOf [("passed", .int), ("failed", .int)]), ("Failed", Ty.recordOf [("reason", .text)])]
  match obs.find? (·.id == "guards:summarise-check:Summary") with
  | none => check "the example has the guards obligation" false
  | some o =>
    expectEq "guards: the goal has the node's types, its case and the guards in edge order" o.goal
      (.guards summary (.anyOutput out none) "Summary"
        [some (exprOf "0 < out.passed + out.failed"), some (exprOf "out.passed + out.failed <= 0")])
  match obs.find? (·.id == "gather:check-completion") with
  | some { goal := .gather _ (.transform tr out), .. } =>
    expectEq "gather: the transform's output may be Wait" (out.names) ["Summarise", "Wait"]
    expectEq "gather: the goal has the transform"
      tr (exprOf "if any(in.results, r => r == none) then Wait\nelse Summarise { name: in.from.check ++ \"-final\" }")
  | _ => check "the example has the gather obligation, with a gather goal" false
  let item ← obligationsOf "examples/corpus-check.json" "check-item"
  match item.find? (·.id == "ensures:route-item") with
  | some { goal := .ensures _ (.transform tr _) ens, .. } => expectEq "ensures: the goal has the transform and the promise" (tr, ens) (exprOf "in", exprOf "out == in")
  | _ => check "the example has the ensures obligation, with an ensures goal" false

  let flows ← flowsOf "examples/corpus-check.json"
  match findFlow flows "corpus-check" with
  | none => check "the example has corpus-check" false
  | some f =>
    expectEq "never: one goal for each edge with a guard" ((neverGoals f).map (·.1)) ["summarised", "nothing-checked"]
    expectEq "never: the goal has the edge's guard" (((neverGoals f).head?).map (·.2))
      (some (.never summary (.anyOutput out none) "Summary" (exprOf "0 < out.passed + out.failed")))
    match f.node? "check-corpus" with
    | some n =>
      expectEq "guardGoal: an edge with no guard has none"
        (match guardGoal f n "Failed" with
         | .guards _ _ tag gs => (tag, gs)
         | _ => ("", [])) ("Failed", [none])
    | none => check "the example has check-corpus" false

  refutes "examples/broken/guards-gap.json" "corpus-check" "guards:summarise-check:Summary"
  refutes "examples/broken/guards-overlap.json" "corpus-check" "guards:summarise-check:Summary"
  refutes "examples/broken/gather-waits-when-full.json" "corpus-check" "gather:check-completion"
  refutes "examples/broken/ensures-broken.json" "check-item" "ensures:route-item"

  -- What the search skips, it skips because the goal isn't about it.
  let g : Goal := .guards .bool (.anyOutput (Fields.ofList [("A", .bool), ("B", .bool)]) none) "A" [none]
  expectEq "fails: another case isn't in scope" (g.fails World.none (.bool true) (.tag "B" (.bool true))) none
  expectEq "fails: one edge with no guard always accepts" (g.fails World.none (.bool true) (.tag "A" (.bool true))) (some false)
  let dead : Goal := .never .bool (.anyOutput (Fields.ofList [("A", .bool)]) none) "A" (exprOf "out and not out")
  expectEq "fails: a guard that never holds" ((dead.fails World.none (.bool true) (.tag "A" (.bool true)), dead.fails World.none (.bool true) (.tag "A" (.bool false)))) (some false, some false)

end Tests.Goal
