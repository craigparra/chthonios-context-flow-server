import Tests.Harness
import Tests.Review
import Flow.Command
open Tests Flow

/-! `flow step` and `flow judge`: one step of a node, and whether an output is one a node may give. -/
namespace Tests.Command
open Tests.Review (flowsOf json txt)

def parse (text : String) : Lean.Json := (Lean.Json.parse text).toOption.getD .null

/-- Compares JSON by its compressed text, whose keys are in one order. -/
def expectJson (name : String) (got : Except String Lean.Json) (want : String) : IO Unit :=
  expectEq name (match got with
    | .ok j => j.compress
    | .error e => s!"error: {e}") (parse want).compress

def step (flows : List Flow.Flow) (flow node input : String) : Except String Lean.Json :=
  stepRequest flows flow node (parse input)

def judge (flows : List Flow.Flow) (flow node input output : String) : Except String Lean.Json :=
  judgeRequest flows flow node (parse input) (parse output)

def run : IO Unit := do
  let good ← flowsOf "examples/corpus-check.json"
  let fan ← flowsOf "Tests/data/each-function.json"
  let eff ← flowsOf "Tests/data/effect.json"
  let claim := "{\"tag\":\"Claim\",\"value\":{\"id\":\"claim-1\"}}"

  expectJson "step: a function node gives its output, its edge and the next node" (step good "check-item" "route-item" claim)
    ("{\"output\":" ++ claim ++ ",\"edge\":\"to-claim\",\"rest\":null," ++
     "\"next\":[{\"flow\":\"check-item\",\"node\":\"check-claim\",\"input\":{\"id\":\"claim-1\"}}]}")
  expectJson "step: names ignore case" (step good "Check-Item" "Route-Item" claim)
    ("{\"output\":" ++ claim ++ ",\"edge\":\"to-claim\",\"rest\":null," ++
     "\"next\":[{\"flow\":\"check-item\",\"node\":\"check-claim\",\"input\":{\"id\":\"claim-1\"}}]}")
  expectJson "step: a gathering node with an empty place waits"
    (step good "corpus-check" "check-completion" "{\"from\":{\"check\":\"c1\",\"items\":[]},\"results\":[null]}")
    "{\"output\":{\"tag\":\"Wait\"},\"edge\":null,\"rest\":{\"waiting\":\"check-completion\"},\"next\":[]}"
  expectJson "step: a case that ends the run" (step fan "one" "look" "{\"n\":4}")
    ("{\"output\":{\"tag\":\"Seen\",\"value\":{\"n\":4}},\"edge\":null," ++
     "\"rest\":{\"ended\":\"look\",\"case\":\"Seen\",\"value\":{\"n\":4}},\"next\":[]}")
  expectJson "step: an each edge gives one next for each element, in order" (step fan "all" "split" "{\"xs\":[1,2]}")
    ("{\"output\":{\"tag\":\"Many\",\"value\":{\"xs\":[1,2]}},\"edge\":\"fan\",\"rest\":null," ++
     "\"next\":[{\"flow\":\"one\",\"node\":\"look\",\"input\":{\"n\":2}},{\"flow\":\"one\",\"node\":\"look\",\"input\":{\"n\":3}}]}")
  expectJson "step: an each edge with no elements goes to the gathering node" (step fan "all" "split" "{\"xs\":[]}")
    ("{\"output\":{\"tag\":\"Many\",\"value\":{\"xs\":[]}},\"edge\":\"fan\",\"rest\":null," ++
     "\"next\":[{\"flow\":\"all\",\"node\":\"meet\",\"input\":{\"from\":{\"xs\":[]},\"results\":[]}}]}")
  expectError "step: a node that isn't a function" (txt <| step good "check-item" "check-claim" "{\"id\":\"claim-1\"}")
    ["check-claim", "function"]
  expectError "step: no such flow" (txt <| step good "nope" "route-item" claim) ["nope"]
  expectError "step: no such node" (txt <| step good "check-item" "nobody" claim) ["nobody"]
  expectError "step: an input of the wrong type" (txt <| step good "check-item" "route-item" "{\"tag\":\"Claim\",\"value\":{}}")
    ["input", "id"]

  let summary := "{\"tag\":\"Summary\",\"value\":{\"passed\":2,\"failed\":0}}"
  expectJson "judge: an output of the node's type" (judge good "corpus-check" "summarise-check" "{\"name\":\"c1-final\"}" summary)
    "{\"ok\":true}"
  match judge good "corpus-check" "summarise-check" "{\"name\":\"c1-final\"}" "{\"tag\":\"Summary\",\"value\":{\"passed\":2}}" with
  | .error e => check s!"judge: a wrong type is an answer, not an error ({e})" false
  | .ok j =>
    expectEq "judge: an output of the wrong type isn't ok" (j.getObjValAs? Bool "ok").toOption (some false)
    check "judge: the reason names the field"
      (Tests.Review.has ((j.getObjValAs? String "reason").toOption.getD "") "failed is missing")
  match judge eff "ask" "q" "{\"n\":1}" "{\"tag\":\"Yes\",\"value\":{\"n\":0}}" with
  | .error e => check s!"judge: breaking ensures is an answer, not an error ({e})" false
  | .ok j =>
    expectEq "judge: an output that breaks ensures isn't ok" (j.getObjValAs? Bool "ok").toOption (some false)
    check "judge: the reason says ensures"
      (Tests.Review.has ((j.getObjValAs? String "reason").toOption.getD "") "ensures")
  expectJson "judge: an output that keeps ensures" (judge eff "ask" "q" "{\"n\":1}" "{\"tag\":\"Yes\",\"value\":{\"n\":5}}") "{\"ok\":true}"
  expectJson "judge: a gathering node may wait"
    (judge good "corpus-check" "check-completion" "{\"from\":{\"check\":\"c1\",\"items\":[]},\"results\":[null]}" "{\"tag\":\"Wait\"}")
    "{\"ok\":true}"
  expectError "judge: an input of the wrong type is refused" (txt <| judge good "corpus-check" "summarise-check" "{}" summary)
    ["input", "name"]
  expectError "judge: a handoff gives nothing to judge" (txt <| judge good "corpus-check" "report" "{\"passed\":1,\"failed\":0}" summary)
    ["report", "handoff"]
  expectError "judge: no such node" (txt <| judge good "corpus-check" "nobody" "{}" summary) ["nobody"]

  let bad ← flowsOf "examples/broken/bind-wrong-type.json"
  expectError "step: a file with faults is refused" (txt <| step bad "check-item" "route-item" claim) ["fault", "bind"]
  expectError "judge: a file with faults is refused"
    (txt <| judge bad "corpus-check" "summarise-check" "{\"name\":\"c1-final\"}" summary) ["fault", "bind"]

end Tests.Command
