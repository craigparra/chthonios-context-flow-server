import Tests.Harness
import Tests.Review
import Tests.Exec
import Flow.Outline
open Tests Flow
open Lean (Json)

/-! `flow outline`: a flow as a player draws it, and the schema of each form. -/
namespace Tests.Outline
open Tests.Review (flowsOf txt has)

/-- What is at a path of keys and indexes, as compact text, or `absent`. -/
def at_ (j : Json) (path : List String) : String :=
  let step := fun (v : Json) (k : String) => match v with
    | .arr xs => k.toNat?.bind (xs[·]?)
    | _ => (v.getObjVal? k).toOption
  ((path.foldl (fun (acc : Option Json) k => acc.bind (step · k)) (some j)).map (·.compress)).getD "absent"

/-- The entry of a list whose `name` is the one given. -/
def named (j : Json) (list name : String) : Json :=
  (((j.getObjValAs? (Array Json) list).toOption.getD #[]).find? (fun x => (x.getObjValAs? String "name").toOption == some name)).getD .null

def ok (name : String) (r : Except String Json) : IO Json := do
  check s!"{name} has an outline ({(txt r).toOption.getD "refused"})" r.isOk
  return r.toOption.getD .null

def run : IO Unit := do
  let loan ← ok "the loan" (outlineRequest (← flowsOf "examples/loan-approval.json") "g1" "Loan-Approval")
  expectEq "the graph and the flow asked for, in small letters" (at_ loan ["graph"], at_ loan ["flow"]) ("\"g1\"", "\"loan-approval\"")
  let f := named loan "flows" "loan-approval"
  expectEq "one flow, and its start" (at_ loan ["flows", "1"], at_ f ["start"]) ("absent", "\"assess\"")
  let within := named f "edges" "within-limit"
  expectEq "a guard as it was written, and where its edge goes" (at_ within ["guard"], at_ within ["from"], at_ within ["case"], at_ within ["to"])
    ("\"out.amount <= Decimal \\\"50000\\\"\"", "\"assess\"", "\"Eligible\"", "\"approve\"")
  check "a bind as it was written" (at_ within ["bind"] != "absent" && at_ within ["bind"] != "\"\"")
  expectEq "what an edge hasn't is left out" (["bound", "otherwise", "each", "via"].map (at_ within [·])) (List.replicate 4 "absent")
  let assess := named f "nodes" "assess"
  check "an input's schema" (has (at_ assess ["in", "properties", "age"]) "integer")
  expectEq "the order its fields were declared in, for a form" (at_ assess ["in", "x-order"])
    "[\"age\",\"defaults\",\"income\",\"expenses\",\"commitments\",\"amount\",\"repayment\"]"
  check "an output's" (has (at_ assess ["out", "oneOf"]) "\"const\":\"Declined\"")
  expectEq "the kind, and the cases that end the run" (at_ assess ["kind"], at_ assess ["ends"]) ("\"function\"", "[\"Declined\"]")
  let officer := named f "nodes" "credit-officer"
  expectEq "a handoff gives nothing" (at_ officer ["kind"], at_ officer ["out"]) ("\"handoff\"", "absent")

  let flows ← flowsOf "examples/corpus-check.json"
  let corpus ← ok "the corpus check" (outlineRequest flows "g1" "corpus-check")
  expectEq "the flow and each it runs, in the file's order" (at_ corpus ["flows", "0", "name"], at_ corpus ["flows", "1", "name"], at_ corpus ["flows", "2"])
    ("\"check-item\"", "\"corpus-check\"", "absent")
  let c := named corpus "flows" "corpus-check"
  let gathers := named c "nodes" "check-completion"
  expectEq "the edge a node gathers" (at_ gathers ["gathers"]) "\"split\""
  check "a gathering node may wait" (has (at_ gathers ["out"]) "\"const\":\"Wait\"")
  expectEq "an each edge: its list, and the flow it runs" (at_ (named c "edges" "split") ["each"], at_ (named c "edges" "split") ["via"])
    ("\"out.items\"", "\"check-item\"")
  expectEq "an example, as an answers file has it" (at_ (named c "nodes" "summarise-check") ["examples", "0"])
    "{\"in\":{\"name\":\"c1-final\"},\"out\":{\"tag\":\"Summary\",\"value\":{\"failed\":0,\"passed\":2}}}"
  expectEq "a node with none has an empty list" (at_ gathers ["examples"]) "[]"
  let item ← ok "one item's check" (outlineRequest flows "g1" "check-item")
  expectEq "a flow that is run by another isn't shown with it" (at_ item ["flows", "0", "name"], at_ item ["flows", "1"]) ("\"check-item\"", "absent")

  let bounded ← ok "a bounded edge" ((Lean.Json.parse Tests.Exec.bounded).bind loadFlows |>.bind (outlineRequest · "g1" "retry"))
  let again := named (named bounded "flows" "retry") "edges" "again"
  expectEq "a bound, and where it goes when it is spent" (at_ again ["bound"], at_ again ["otherwise"]) ("2", "\"give-up\"")
  let nested ← ok "a flow node" ((Lean.Json.parse Tests.Exec.nested).bind loadFlows |>.bind (outlineRequest · "g1" "outer"))
  expectEq "the flow a node stands for" (at_ (named (named nested "flows" "outer") "nodes" "call") ["runs"]) "\"inner\""

  let calls ← ok "provided interfaces" (outlineRequest (← flowsOf "Tests/data/calls.json") "g1" "in-transform")
  let twice := named (named calls "flows" "in-transform") "provided" "my.twice"
  check "an interface's parameters and result" (has (at_ twice ["in", "properties", "n"]) "integer" && has (at_ twice ["out"]) "integer")
  expectEq "and what it promises" (at_ twice ["ensures"]) "\"out == n + n\""
  check "no outline refers to a schema elsewhere" ([loan, corpus, item, bounded, nested, calls].all (fun j => !has j.compress "$ref"))

  expectError "a flow with faults has no outline" (txt (outlineRequest (← flowsOf "examples/broken/bind-wrong-type.json") "g1" "corpus-check")) ["fault", "bind"]
  expectError "nor has one that isn't there" (txt (outlineRequest flows "g1" "nope")) ["nope"]

end Tests.Outline
