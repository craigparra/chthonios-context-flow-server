import Tests.Harness
import Tests.Exec
import Tests.Review
import Tests.Command
import Flow.Trace
open Tests Flow
open Lean (Json)

/-! A trace: a run with each visit's place in it. -/
namespace Tests.Trace
open Tests.Exec (loadText inputOf bounded nested)
open Tests.Review (flowsOf txt has)
open Tests.Command (parse)

def traceOf (flows : List Flow.Flow) (flow input : String) (answers : Answers := fun _ _ _ => none) : Flow.Trace :=
  match findFlow flows flow with
  | some f => Flow.trace World.none flows f answers (inputOf flows flow input) (fuel flows f)
  | none => ⟨[], .broken flow "no such flow", ""⟩

def placesOf (t : Flow.Trace) : List (String × Option String × Option Nat × Option Nat) :=
  t.visits.map (fun v => (v.id, v.parent, v.element, v.left))

def run : IO Unit := do
  let b := traceOf (loadText bounded) "retry" "{\"n\":0}"
  expectEq "a bound counts down, and is spent" (placesOf b)
    [("0", none, none, some 2), ("1", none, none, some 1), ("2", none, none, some 0), ("3", none, none, none)]
  let n := traceOf (loadText nested) "outer" "{\"n\":4}"
  expectEq "a flow inside a flow" (placesOf n) [("0", none, none, none), ("0/0", some "0", none, none), ("1", none, none, none)]
  let flows ← flowsOf "examples/corpus-check.json"
  let ex := exampleAnswers World.none flows
  let c := traceOf flows "corpus-check" "{\"corpus\":\"handbook\"}" ex
  expectEq "each element's run" ((placesOf c).map (fun (id, parent, element, _) => (id, parent, element)))
    [("0", none, none), ("0#0/0", some "0", some 0), ("0#0/1", some "0", some 0), ("0#1/0", some "0", some 1), ("0#1/1", some "0", some 1),
     ("1", none, none), ("2", none, none), ("3", none, none)]
  let w := traceOf flows "corpus-check" "{\"corpus\":\"handbook\"}" (fun f n i => if n == "check-unit" then none else ex f n i)
  expectEq "an unanswered element leaves the others their ids" (w.visits.map (·.id)) ["0", "0#0/0", "0#0/1", "0#1/0", "0#1/1", "1"]
  expectEq "the visit each run rests at" [b.at_, n.at_, c.at_, w.at_] ["3", "1", "3", "1"]

end Tests.Trace
