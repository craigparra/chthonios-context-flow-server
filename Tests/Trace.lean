import Tests.Harness
import Tests.Exec
import Tests.Review
import Tests.Command
import Tests.Outline
import Flow.TraceReport
open Tests Flow
open Lean (Json)

/-! A trace: a run with each visit's place in it. -/
namespace Tests.Trace
open Tests.Exec (loadText inputOf bounded nested)
open Tests.Review (flowsOf txt has)
open Tests.Command (parse)
open Tests.Outline (at_)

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

def ask (flows : List Flow.Flow) (flow input : String) (answers : Option String := none) : Except String Json :=
  traceRequest flows "g1" flow (parse input) (answers.map parse)

def got (r : Except String Json) : Json := match r with
  | .ok j => j
  | .error e => Json.mkObj [("error", .str e)]

def pendingOf (r : Except String Json) : List Json := ((got r).getObjValAs? (Array Json) "pending").toOption.getD #[] |>.toList
/-- Each pending answer's key, and the visits that wait for it. -/
def waits (r : Except String Json) : List (String × String) := (pendingOf r).map (fun p => (at_ p ["key"], at_ p ["visits"]))

/-- A visit as `run` prints it. -/
def bare (v : Json) : Json := match v with
  | .obj kvs => Json.mkObj (kvs.toList.filter (fun (k, _) => ["flow", "node", "in", "out", "edge"].contains k))
  | other => other

/-- Whether a trace without what it adds is what `run` prints, given the same answers. -/
def sameAsRun (flows : List Flow.Flow) (flow input answers : String) : Bool :=
  match ask flows flow input (some answers), runRequest flows flow (parse input) (some (parse answers)) with
  | .ok t, .ok r =>
    let visits := ((t.getObjValAs? (Array Json) "visits").toOption.getD #[]).map bare
    (Json.arr visits).compress == at_ r ["visits"] && at_ t ["rest"] == at_ r ["rest"] && visits.size > 0
  | _, _ => false

/-- Each element's flow starts at a node called as the one that took the edge. -/
def alike : String := "{\"flows\": [
  {\"name\": \"one\", \"start\": \"split\", \"nodes\": [
    {\"name\": \"split\", \"kind\": \"function\", \"in\": \"{ n: Int }\", \"out\": \"| Seen { n: Int }\", \"ends\": [\"Seen\"], \"transform\": \"Seen { n: in.n }\"}], \"edges\": []},
  {\"name\": \"all\", \"start\": \"split\", \"types\": \"provided my.twice(n: Int): Int\", \"nodes\": [
    {\"name\": \"split\", \"kind\": \"function\", \"in\": \"{ xs: List Int }\", \"out\": \"| Many { xs: List Int }\", \"transform\": \"Many { xs: in.xs }\"},
    {\"name\": \"meet\", \"kind\": \"function\", \"gathers\": \"fan\", \"in\": \"{ from: { xs: List Int }, results: List (| Seen { n: Int })? }\", \"out\": \"| Done\", \"ends\": [\"Done\"], \"transform\": \"if any(in.results, r => r == none) then Wait else Done\"}],
   \"edges\": [{\"name\": \"fan\", \"from\": \"split\", \"case\": \"Many\", \"to\": \"meet\", \"each\": \"out.xs\", \"via\": \"one\", \"bind\": \"{ n: my.twice(it) }\"}]}]}"

/-- Two elements whose answers wait for one call, and a gathering node that needs it too. -/
def shared : String := "{\"flows\": [
  {\"name\": \"child\", \"start\": \"ask\", \"types\": \"provided my.twice(n: Int): Int\", \"nodes\": [
    {\"name\": \"ask\", \"kind\": \"effect\", \"in\": \"{ n: Int, k: Int }\", \"out\": \"| Said { m: Int } | No\", \"ends\": [\"Said\", \"No\"], \"ensures\": \"match out { Said s => s.m == my.twice(in.k) No => true }\"}], \"edges\": []},
  {\"name\": \"all\", \"start\": \"split\", \"types\": \"provided my.twice(n: Int): Int\", \"nodes\": [
    {\"name\": \"split\", \"kind\": \"function\", \"in\": \"{ xs: List Int }\", \"out\": \"| Many { xs: List Int }\", \"transform\": \"Many { xs: in.xs }\"},
    {\"name\": \"meet\", \"kind\": \"function\", \"gathers\": \"fan\", \"in\": \"{ from: { xs: List Int }, results: List (| Said { m: Int } | No)? }\", \"out\": \"| Done { m: Int }\", \"ends\": [\"Done\"], \"transform\": \"Done { m: my.twice(1) }\"}],
   \"edges\": [{\"name\": \"fan\", \"from\": \"split\", \"case\": \"Many\", \"to\": \"meet\", \"each\": \"out.xs\", \"via\": \"child\", \"bind\": \"{ n: it, k: 1 }\"}]}]}"

def loanAt (amount : String) : String :=
  "{\"age\":34,\"defaults\":0,\"income\":\"6200.00\",\"expenses\":\"2400.00\",\"commitments\":\"650.00\",\"amount\":\"" ++ amount ++ "\",\"repayment\":\"510.00\"}"

def runReport : IO Unit := do
  -- Guards, and where a run went
  let loans ← flowsOf "examples/loan-approval.json"
  let loan := got (ask loans "Loan-Approval" (loanAt "60000"))
  expectEq "each guard, in the flow's order, and where it went" (at_ loan ["visits", "0", "guards"], at_ loan ["visits", "0", "to"])
    ("[{\"edge\":\"within-limit\",\"holds\":false},{\"edge\":\"above-limit\",\"holds\":true}]", "\"credit-officer\"")
  expectEq "the graph, the visit it rests at, and nothing pending" (at_ loan ["graph"], at_ loan ["at"], at_ loan ["pending"]) ("\"g1\"", "\"1\"", "[]")
  expectEq "a handoff gives nothing and goes nowhere" (["out", "to", "guards", "bound", "parent", "element"].map (fun k => at_ loan ["visits", "1", k])) (List.replicate 6 "absent")
  let small := got (ask loans "loan-approval" (loanAt "25000"))
  expectEq "a case that ends the run has no guards" (at_ small ["visits", "1", "guards"], at_ small ["rest", "ended"]) ("absent", "\"approve\"")
  let again := got (ask (loadText bounded) "retry" "{\"n\":0}")
  expectEq "a bound: what was left, and when it was spent"
    ((List.range 3).map (fun i => (at_ again ["visits", toString i, "bound"], at_ again ["visits", toString i, "to"])))
    [("{\"left\":2,\"otherwise\":false}", "\"try\""), ("{\"left\":1,\"otherwise\":false}", "\"try\""), ("{\"left\":0,\"otherwise\":true}", "\"give-up\"")]
  expectEq "an edge without a guard holds" (at_ again ["visits", "0", "guards"]) "[{\"edge\":\"again\",\"holds\":true}]"
  let inner := got (ask (loadText nested) "outer" "{\"n\":4}")
  expectEq "a flow node goes to the next node of its own flow" (at_ inner ["visits", "0", "to"], at_ inner ["visits", "1", "to"], at_ inner ["visits", "1", "parent"])
    ("\"show\"", "absent", "\"0\"")

  -- What a run waits for
  let corpus ← flowsOf "examples/corpus-check.json"
  let handbook := "{\"corpus\":\"handbook\"}"
  let first := ask corpus "corpus-check" handbook
  expectEq "with no answers it waits at the first effect, and uses no example" (waits first) [("\"corpus-check/check-corpus\"", "[\"0\"]")]
  let entry := (pendingOf first).headD .null
  expectEq "what it is asked" (at_ entry ["flow"], at_ entry ["node"], at_ entry ["in"]) ("\"corpus-check\"", "\"check-corpus\"", handbook)
  check "the example that has this input is offered, and no other" (has (at_ entry ["examples", "0"]) "\"Listed\"" && at_ entry ["examples", "1"] == "absent")
  check "the answer's schema" (has (at_ entry ["answer", "oneOf"]) "\"const\":\"Listed\"" && !has entry.compress "$ref")
  let listed := fun (ids : List String) => "{\"corpus-check/check-corpus\":[{\"in\":" ++ handbook ++ ",\"out\":{\"tag\":\"Listed\",\"value\":{\"check\":\"c1\",\"items\":[" ++ ",".intercalate ids ++ "]}}}]}"
  let claim := "{\"tag\":\"Claim\",\"value\":{\"id\":\"claim-1\"}}"
  let unit := "{\"tag\":\"Unit\",\"value\":{\"id\":\"unit-1\"}}"
  let both := ask corpus "corpus-check" handbook (some (listed [claim, unit]))
  expectEq "two elements wait at once" (waits both) [("\"check-item/check-claim\"", "[\"0#0/1\"]"), ("\"check-item/check-unit\"", "[\"0#1/1\"]")]
  expectEq "while the run waits to gather them" (at_ (got both) ["rest"], at_ (got both) ["at"]) ("{\"waiting\":\"check-completion\"}", "\"1\"")
  expectEq "an element's number" (at_ (got both) ["visits", "4", "element"], at_ (got both) ["visits", "4", "parent"]) ("1", "\"0\"")
  expectEq "a node that waits has no guards" (at_ (got both) ["visits", "5", "node"], at_ (got both) ["visits", "5", "guards"]) ("\"check-completion\"", "absent")
  expectEq "one question asked twice is pending once" (waits (ask corpus "corpus-check" handbook (some (listed [claim, claim])))) [("\"check-item/check-claim\"", "[\"0#0/1\",\"0#1/1\"]")]

  -- Provided interfaces
  let calls ← flowsOf "Tests/data/calls.json"
  let t3 := "\"my.twice\":[{\"in\":{\"n\":3},\"out\":6}]"
  let said := fun (m : Nat) => "\"in-ensures/ask\":[{\"in\":{\"n\":3},\"out\":{\"tag\":\"Said\",\"value\":{\"m\":" ++ toString m ++ "}}}]"
  let call := (pendingOf (ask calls "in-transform" "{\"n\":3}")).headD .null
  expectEq "a call that stopped the run" (["key", "interface", "flow", "node", "visits", "in", "for"].map (at_ call [·]))
    ["\"my.twice\"", "\"my.twice\"", "\"in-transform\"", "\"t\"", "[\"0\"]", "{\"n\":3}", "absent"]
  check "its answer's schema" (has (at_ call ["answer"]) "integer")
  let guard := got (ask calls "in-guard" "{\"n\":3}")
  expectEq "a guard that is stuck is neither" (at_ guard ["visits", "0", "guards", "0"]) "{\"edge\":\"is-even\",\"holds\":null}"
  let waiting := ask calls "in-ensures" "{\"n\":3}" (some ("{" ++ said 6 ++ "}"))
  expectEq "an answer whose ensures needs a call waits, after the call" (waits waiting) [("\"my.twice\"", "[\"0\"]"), ("\"in-ensures/ask\"", "[\"0\"]")]
  expectEq "the call says what it is for, and the node what it was given"
    (((pendingOf waiting)[0]?.map (at_ · ["for"])), ((pendingOf waiting)[1]?.map (at_ · ["given"])))
    (some "[\"in-ensures/ask\"]", some "{\"tag\":\"Said\",\"value\":{\"m\":6}}")
  let done := ask calls "in-ensures" "{\"n\":3}" (some ("{" ++ said 6 ++ "," ++ t3 ++ "}"))
  expectEq "with the call answered it ends" (waits done, at_ (got done) ["rest", "ended"]) ([], "\"ask\"")
  let saidTo := fun (n : Nat) => "{\"in\":{\"n\":" ++ toString n ++ ",\"k\":1},\"out\":{\"tag\":\"Said\",\"value\":{\"m\":2}}}"
  let one := ask (loadText shared) "all" "{\"xs\":[7,8]}" (some ("{\"child/ask\":[" ++ saidTo 7 ++ "," ++ saidTo 8 ++ "]}"))
  expectEq "one call is pending once, for each answer that waits for it and the node it stopped" (waits one)
    [("\"my.twice\"", "[\"0#0/0\",\"0#1/0\",\"1\"]"), ("\"child/ask\"", "[\"0#0/0\"]"), ("\"child/ask\"", "[\"0#1/0\"]")]
  expectEq "it says which nodes it is for, each once" ((pendingOf one)[0]?.map (at_ · ["for"])) (some "[\"child/ask\"]")
  let no := "{\"in\":{\"n\":7,\"k\":1},\"out\":{\"tag\":\"No\"}}"
  for (name, answers) in [("under a plain name", "{\"ask\":[" ++ no ++ "],\"child/ask\":[" ++ saidTo 7 ++ "]}"), ("later under the same", "{\"child/ask\":[" ++ saidTo 7 ++ "," ++ no ++ "]}")] do
    let r := ask (loadText shared) "child" "{\"n\":7,\"k\":1}" (some answers)
    expectEq s!"an answer that waits isn't replaced by another {name}" (waits r, at_ (got r) ["rest", "unanswered"])
      ([("\"my.twice\"", "[\"0\"]"), ("\"child/ask\"", "[\"0\"]")], "\"ask\"")
  let elsewhere := ask calls "in-ensures" "{\"n\":4}" (some ("{" ++ said 6 ++ "}"))
  expectEq "an answer that waits, for a question this run doesn't ask, is passed over" (waits elsewhere) [("\"in-ensures/ask\"", "[\"0\"]")]
  let stuck := ask (loadText alike) "all" "{\"xs\":[5,6]}" (some "{\"my.twice\":[{\"in\":{\"n\":5},\"out\":10}]}")
  expectEq "a call an each edge needs is its own visit's, though an element's node has the same name" (waits stuck, at_ (got stuck) ["at"]) ([("\"my.twice\"", "[\"0\"]")], "\"0\"")

  -- What is refused
  expectError "an answer of the wrong type" (txt (ask calls "in-ensures" "{\"n\":3}" (some "{\"in-ensures/ask\":[{\"in\":{\"n\":3},\"out\":{\"tag\":\"No\"}}]}"))) ["in-ensures/ask", "answer 0", "No"]
  expectError "an answer that breaks the ensures" (txt (ask calls "in-ensures" "{\"n\":3}" (some ("{" ++ said 7 ++ "," ++ t3 ++ "}")))) ["ask", "ensures"]
  expectError "an input of the wrong type" (txt (ask corpus "corpus-check" "{}")) ["input", "corpus"]
  expectError "a flow with faults" (txt (ask (← flowsOf "examples/broken/bind-wrong-type.json") "corpus-check" handbook)) ["fault", "bind"]

  -- A trace is a run
  let fan ← flowsOf "Tests/data/each-function.json"
  let from_ := fun (path : String) => (IO.FS.readFile path : IO String)
  for (name, flows, flow, input, answers) in [
      ("the loan", loans, "loan-approval", loanAt "60000", "{}"),
      ("the corpus check with no answers", corpus, "corpus-check", handbook, "{}"),
      ("the corpus check with its answers file", corpus, "corpus-check", handbook, ← from_ "examples/answers.json"),
      ("the corpus check with two waiting", corpus, "corpus-check", handbook, listed [claim, unit]),
      ("the echo", ← flowsOf "examples/fading-echo.json", "echo-text", ← from_ "examples/echo-text-in.json", "{}"),
      ("the order", ← flowsOf "examples/order.json", "order-total", ← from_ "examples/order-in.json", "{}"),
      ("the label without its answer", ← flowsOf "examples/label.json", "label-file", ← from_ "examples/label-in.json", "{}"),
      ("the label", ← flowsOf "examples/label.json", "label-file", ← from_ "examples/label-in.json", ← from_ "examples/label-answers.json"),
      ("a bound", loadText bounded, "retry", "{\"n\":0}", "{}"), ("a flow in a flow", loadText nested, "outer", "{\"n\":4}", "{}"),
      ("a fan-out", fan, "all", "{\"xs\":[1,2,3]}", "{}"), ("a stuck guard", calls, "in-guard", "{\"n\":3}", "{}"),
      ("a stuck each", loadText alike, "all", "{\"xs\":[5,6]}", "{\"my.twice\":[{\"in\":{\"n\":5},\"out\":10}]}")] do
    check s!"the trace of {name} is its run" (sameAsRun flows flow input answers)
  let start ← IO.monoMsNow
  let many := got (ask fan "all" ("{\"xs\":[" ++ ",".intercalate ((List.range 1000).map toString) ++ "]}"))
  let size := many.compress.length
  let took := (← IO.monoMsNow) - start
  check s!"a fan-out of 1,000 is traced in ten seconds ({took} ms, {size} characters)" (took < 10000 && at_ many ["at"] == "\"1\"")

end Tests.Trace
