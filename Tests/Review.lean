import Tests.Harness
import Tests.Structure
import Flow.Command
open Tests Flow

/-! Tests for what the review of the whole branch found. -/
namespace Tests.Review

def has (text word : String) : Bool := (text.splitOn word).length > 1

def json (path : String) : IO Lean.Json := do
  match Lean.Json.parse (← IO.FS.readFile path) with
  | .ok j => return j
  | .error e =>
    check s!"{path} is JSON ({e})" false
    return .null

def flowsOf (path : String) : IO (List Flow.Flow) := do
  match loadFlows (← json path) with
  | .ok fs => return fs
  | .error e =>
    check s!"{path} loads ({e})" false
    return []

def restOf (r : Except String Lean.Json) : String :=
  match r with
  | .ok j => ((j.getObjVal? "rest").map (·.compress)).toOption.getD "no rest"
  | .error e => s!"error: {e}"

def txt (r : Except String Lean.Json) : Except String String := r.map (·.compress)

def run : IO Unit := do
  -- 1. A flow node can't carry a promise that nothing checks.
  Tests.Structure.expectFault "flow-node-with-ensures" "corpus-check" "one-item" "ensures"
  let noEdge ← flowsOf "Tests/data/flow-node-no-edge.json"
  expectEq "a flow node's guards are tried on every output of its type"
    ((noEdge.map (fun f => checkFlow noEdge f 3 10000)).map (·.status)) ["sound", "unsound"]

  -- 2. An example must keep its node's promise, and so must an answer.
  Tests.Structure.expectFault "example-breaks-ensures" "check-item" "check-unit" "ensures"
  let eff ← flowsOf "Tests/data/effect.json"
  let input := Lean.Json.mkObj [("n", (1 : Nat))]
  expectEq "answers: a node's name ignores case"
    (restOf (runRequest eff "ask" input (some (← json "Tests/data/answers-good.json"))))
    "{\"case\":\"Yes\",\"ended\":\"q\",\"value\":{\"n\":5}}"
  expectError "answers: one that breaks ensures is refused"
    (txt <| runRequest eff "ask" input (some (← json "Tests/data/answers-break-ensures.json"))) ["q", "ensures"]
  expectError "answers: one of the wrong type is refused"
    (txt <| runRequest eff "ask" input (some (← json "Tests/data/answers-wrong-type.json"))) ["q", "answer 0"]
  expectError "answers: a node that doesn't exist is refused"
    (txt <| runRequest eff "ask" input (some (← json "Tests/data/answers-unknown-node.json"))) ["nobody"]
  expectError "answers: a file that isn't an object is refused"
    (txt <| runRequest eff "ask" input (some (← json "Tests/data/answers-not-object.json"))) ["object"]
  expectError "run: a flow that doesn't exist" (txt <| runRequest eff "nope" input none) ["nope"]
  expectError "run: an input of the wrong type" (txt <| runRequest eff "ask" (Lean.Json.mkObj [("n", "x")]) none) ["input"]

  -- 5. `run` refuses a file with faults.
  let bad ← flowsOf "examples/broken/bind-wrong-type.json"
  expectError "run: a file with faults is refused"
    (txt <| runRequest bad "corpus-check" (Lean.Json.mkObj [("corpus", "handbook")]) none) ["fault", "bind"]

  -- 6. The rest is printed by the flow the run rests in.
  let ends ← flowsOf "Tests/data/flow-node-ends.json"
  expectEq "a flow node that ends the run: the value is printed"
    (restOf (runRequest ends "top" (Lean.Json.mkObj []) none))
    "{\"case\":\"A\",\"ended\":\"f\",\"value\":{\"b\":false,\"t\":\"x\"}}"
  check "a flow node with no edge for its output: the output is printed"
    (has (restOf (runRequest noEdge "top" (Lean.Json.mkObj []) none)) "\"output\":{\"tag\":\"A\"")

  -- 7. A field that isn't one is refused, and named.
  expectError "a misspelt field is named" (← Tests.Structure.load "broken/unknown-field.json")
    ["flow check-item", "node route-item", "ensure"]

  -- 3. The search stays within its cap whatever the bound.
  let wide := Ty.list (Ty.recordOf [("a", .list .int), ("b", .list .int), ("c", .text)])
  let (vs, cut) := candidates wide 6 2000
  expectEq "a wide type at bound 6: the cap holds and the search says it was cut" (vs.length, cut) (2000, true)
  expectEq "a wide type at bound 6: no value twice" vs.eraseDups.length 2000
  let good ← flowsOf "examples/corpus-check.json"
  expectEq "the example at bound 6" ((good.map (fun f => checkFlow good f 6 10000)).map (·.status)) ["open", "open"]

  -- 4. A long chain is checked in good time.
  let chain ← flowsOf "Tests/data/chain-60.json"
  let t0 ← IO.monoMsNow
  expectEq "a chain of 60 nodes has no faults" (chain.flatMap (fun f => (faultsOf chain f).map (·.message))) []
  let t1 ← IO.monoMsNow
  check s!"a chain of 60 nodes is checked within 10 seconds (took {t1 - t0} ms)" (t1 - t0 < 10000)

  -- From the review of the types: an operator's left operand is typed once, so a long sum is checked in good time,
  -- whether it is right, wrong at its far end, or a comparison of two long sums.
  let sum := fun (first : String) => " + ".intercalate (first :: List.replicate 59 "n")
  let timed := fun (src : String) => do
    let t0 ← IO.monoMsNow
    let got := (parseExpr src).bind (typeOf [("n", .int), ("t", .text)] none)
    let t1 ← IO.monoMsNow
    return (got, t1 - t0)
  let (got, ms) ← timed (sum "n")
  expectEq "a sum of 60 terms is an Int" got.toOption (some Ty.int)
  check s!"a sum of 60 terms is typed within 2 seconds (took {ms} ms)" (ms < 2000)
  let (got, ms) ← timed (sum "t")
  check "a sum of 60 terms that starts with text is a fault that says Int was expected"
    (match got with | .error e => has e "expected Int, found Text" | .ok _ => false)
  check s!"and the fault is found within 2 seconds (took {ms} ms)" (ms < 2000)
  let (got, ms) ← timed (sum "n" ++ " < " ++ sum "n" ++ " * " ++ sum "n")
  expectEq "a comparison of long sums is a Bool" got.toOption (some Ty.bool)
  check s!"and is typed within 2 seconds (took {ms} ms)" (ms < 2000)
  let (got, ms) ← timed ("default(none, " ++ sum "n" ++ ") + " ++ sum "n")
  expectEq "a left operand that needs to know an Int is expected is still typed" got.toOption (some Ty.int)
  check s!"within 2 seconds (took {ms} ms)" (ms < 2000)

end Tests.Review
