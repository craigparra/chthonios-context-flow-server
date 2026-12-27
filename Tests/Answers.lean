import Tests.Harness
import Tests.Review
import Tests.Command
import Flow.Command
open Tests Flow

/-! A run with a provided interface's answers: what an answers file may hold, and where a run rests without one. -/
namespace Tests.Answers
open Tests.Review (flowsOf restOf txt has)
open Tests.Command (parse expectJson)

def twiceParams : Fields := .cons "n" .int .nil
def twice (e : Expr) : Expr := .provided "my.twice" twiceParams .int (.cons e .nil)
def even (e : Expr) : Expr := .provided "my.even" twiceParams .bool (.cons e .nil)
def int (n : Int) : Expr := .lit (.int n)

def run : IO Unit := do
  let flows ← flowsOf "Tests/data/calls.json"
  let go := fun (flow input answers : String) => restOf (runRequest flows flow (parse input) (some (parse answers)))
  let refused := fun (answers : String) => txt (runRequest flows "in-transform" (parse "{\"n\":3}") (some (parse answers)))
  let lacks := fun (interface node input : String) =>
    "{\"in\":" ++ input ++ ",\"node\":\"" ++ node ++ "\",\"unanswered\":\"" ++ interface ++ "\"}"
  let t3 := "{\"in\":{\"n\":3},\"out\":6}"

  -- The table, and the first call it lacks
  let table : World := World.ofTable [("my.twice", twiceParams, .int, [.int 3], .int 6)]
  expectEq "a table answers what it holds" (table "my.twice" twiceParams .int [.int 3]) (some (.int 6))
  expectEq "and nothing for other arguments" (table "my.twice" twiceParams .int [.int 4]) none
  expectEq "nor for the same name with another signature" (table "my.twice" (.cons "n" .text .nil) .text [.int 3]) none
  expectEq "an expression that is answered lacks nothing" (firstUnanswered table [] (twice (int 3))) none
  expectEq "the first call the world doesn't answer, with its arguments' values"
    (firstUnanswered table [("x", .int 4)] (twice (.var "x"))) (some ("my.twice", twiceParams, [.int 4]))
  expectEq "an argument's call comes before the call it is given to"
    (firstUnanswered World.none [] (even (twice (int 3)))) (some ("my.twice", twiceParams, [.int 3]))
  expectEq "the left of an operator comes before the right"
    (firstUnanswered table [] (.bin .add (twice (int 3)) (twice (int 5)))) (some ("my.twice", twiceParams, [.int 5]))
  expectEq "only the branch that is taken is looked at"
    (firstUnanswered World.none [] (.ite (.lit (.bool true)) (int 1) (twice (int 3)))) none
  expectEq "an expression stuck for another reason lacks no answer"
    (firstUnanswered World.none [] (.bin .add (.var "nobody") (int 1))) none

  -- A run with every answer ends as worked out by hand
  expectEq "a transform's call is answered" (go "in-transform" "{\"n\":3}" ("{\"my.twice\":[" ++ t3 ++ "]}"))
    "{\"case\":\"Done\",\"ended\":\"t\",\"value\":{\"m\":6}}"
  expectEq "a guard's call picks the edge" (go "in-guard" "{\"n\":3}" "{\"my.even\":[{\"in\":{\"n\":3},\"out\":false}]}")
    "{\"handedOff\":\"odd\",\"input\":{\"n\":3}}"
  expectEq "a bind's call gives the next input" (go "in-bind" "{\"n\":3}" ("{\"my.twice\":[" ++ t3 ++ "]}"))
    "{\"handedOff\":\"done\",\"input\":{\"n\":6}}"
  expectEq "an each edge's list comes from a call" (go "in-each" "{\"n\":2}" "{\"my.upto\":[{\"in\":{\"n\":2},\"out\":[1,2]}]}")
    "{\"case\":\"Done\",\"ended\":\"meet\"}"
  expectEq "a fold's calls are answered in turn"
    (go "in-fold" "{\"xs\":[1,2]}" "{\"my.twice\":[{\"in\":{\"n\":0},\"out\":0},{\"in\":{\"n\":1},\"out\":2}]}")
    "{\"case\":\"Done\",\"ended\":\"t\",\"value\":{\"m\":4}}"
  expectEq "a flow run by a flow node is answered" (go "in-sub" "{\"n\":3}" ("{\"my.twice\":[" ++ t3 ++ "]}"))
    "{\"handedOff\":\"show\",\"input\":{\"m\":6}}"
  expectEq "the same answer given twice is one answer" (go "in-transform" "{\"n\":3}" ("{\"my.twice\":[" ++ t3 ++ "," ++ t3 ++ "]}"))
    "{\"case\":\"Done\",\"ended\":\"t\",\"value\":{\"m\":6}}"

  -- A call with no answer, wherever it is
  expectEq "in a transform" (go "in-transform" "{\"n\":3}" "{}") (lacks "my.twice" "t" "{\"n\":3}")
  expectEq "in a guard: no edge is taken" (go "in-guard" "{\"n\":3}" "{}") (lacks "my.even" "look" "{\"n\":3}")
  expectEq "in a bind" (go "in-bind" "{\"n\":3}" "{}") (lacks "my.twice" "look" "{\"n\":3}")
  expectEq "in an each edge's list" (go "in-each" "{\"n\":2}" "{}") (lacks "my.upto" "split" "{\"n\":2}")
  expectEq "in an each edge's bind" (go "in-each-bind" "{\"xs\":[5]}" "{}") (lacks "my.twice" "split" "{\"n\":5}")
  expectEq "in a gathering node" (go "in-gather" "{\"xs\":[5,6]}" "{}") (lacks "my.even" "meet" "{\"n\":2}")
  expectEq "inside filter, at the first element" (go "in-filter" "{\"xs\":[1,2]}" "{}") (lacks "my.even" "t" "{\"n\":1}")
  expectEq "inside filter, at a later element"
    (go "in-filter" "{\"xs\":[1,2]}" "{\"my.even\":[{\"in\":{\"n\":1},\"out\":false}]}") (lacks "my.even" "t" "{\"n\":2}")
  expectEq "inside fold, at the start" (go "in-fold" "{\"xs\":[1,2]}" "{}") (lacks "my.twice" "t" "{\"n\":0}")
  expectEq "inside fold, with the value so far"
    (go "in-fold" "{\"xs\":[1,2]}" "{\"my.twice\":[{\"in\":{\"n\":0},\"out\":0}]}") (lacks "my.twice" "t" "{\"n\":1}")
  expectEq "in a flow run by a flow node" (go "in-sub" "{\"n\":3}" "{}") (lacks "my.twice" "t" "{\"n\":3}")
  expectEq "with no answers file, as with an empty one"
    (restOf (runRequest flows "in-transform" (parse "{\"n\":3}") none)) (lacks "my.twice" "t" "{\"n\":3}")

  -- Adding the answer the rest names goes one call further
  expectEq "the first of two calls" (go "two-calls" "{\"n\":3}" "{}") (lacks "my.twice" "t" "{\"n\":3}")
  expectEq "then the second" (go "two-calls" "{\"n\":3}" ("{\"my.twice\":[" ++ t3 ++ "]}")) (lacks "my.twice" "t" "{\"n\":4}")
  expectEq "then the end" (go "two-calls" "{\"n\":3}" ("{\"my.twice\":[" ++ t3 ++ ",{\"in\":{\"n\":4},\"out\":8}]}"))
    "{\"case\":\"Done\",\"ended\":\"t\",\"value\":{\"m\":14}}"

  -- An answer that doesn't fit
  expectError "an argument of the wrong type" (refused "{\"my.twice\":[{\"in\":{\"n\":\"x\"},\"out\":6}]}")
    ["my.twice", "answer 0", "in"]
  expectError "a result of the wrong type" (refused ("{\"my.twice\":[" ++ t3 ++ ",{\"in\":{\"n\":4},\"out\":\"x\"}]}"))
    ["my.twice", "answer 1", "out"]
  expectError "an answer that breaks the contract" (refused "{\"my.twice\":[{\"in\":{\"n\":3},\"out\":7}]}")
    ["my.twice", "answer 0", "contract", "out == n + n"]
  expectError "an interface no flow declares" (refused "{\"my.nothing\":[{\"in\":{\"n\":3},\"out\":7}]}") ["my.nothing"]
  expectError "two answers for the same arguments that differ"
    (refused "{\"my.even\":[{\"in\":{\"n\":3},\"out\":true},{\"in\":{\"n\":3},\"out\":false}]}")
    ["my.even", "answer 1", "different"]
  expectError "an argument too few" (refused "{\"my.twice\":[{\"in\":{},\"out\":6}]}") ["my.twice", "answer 0", "in", "n"]
  expectError "an answer without its arguments" (refused "{\"my.twice\":[{\"out\":6}]}") ["my.twice", "answer 0", "in is missing"]
  expectError "answers that aren't a list" (refused "{\"my.twice\":{}}") ["my.twice", "list"]
  let like ← flowsOf "Tests/data/calls-named-like.json"
  expectError "a name that is both a node and an interface"
    (txt (runRequest like "named-like" (parse "{\"n\":3}") (some (parse "{\"my.even\":[{\"in\":{\"n\":3},\"out\":true}]}"))))
    ["my.even", "both a node and a provided interface"]

  -- One name with two signatures, in two flows
  let both := "{\"my.twice\":[" ++ t3 ++ ",{\"in\":{\"n\":\"ab\"},\"out\":\"abab\"}]}"
  expectEq "an answer is read by the signature it fits" (go "other-sig" "{\"n\":\"ab\"}" both)
    "{\"case\":\"Done\",\"ended\":\"t\",\"value\":{\"m\":\"abab\"}}"
  expectEq "and the other flow has its own" (go "in-transform" "{\"n\":3}" both)
    "{\"case\":\"Done\",\"ended\":\"t\",\"value\":{\"m\":6}}"
  expectError "an answer that fits neither is refused" (refused "{\"my.twice\":[{\"in\":{\"n\":true},\"out\":6}]}")
    ["my.twice", "answer 0"]

  -- A node's answer, when its ensures calls an interface
  let said := fun (m : Nat) => "\"ask\":[{\"in\":{\"n\":3},\"out\":{\"tag\":\"Said\",\"value\":{\"m\":" ++ toString m ++ "}}}]"
  expectEq "a node's answer is held to an ensures that calls an interface"
    (go "in-ensures" "{\"n\":3}" ("{" ++ said 6 ++ ",\"my.twice\":[" ++ t3 ++ "]}"))
    "{\"case\":\"Said\",\"ended\":\"ask\",\"value\":{\"m\":6}}"
  expectError "and refused when it breaks it"
    (txt (runRequest flows "in-ensures" (parse "{\"n\":3}") (some (parse ("{" ++ said 7 ++ ",\"my.twice\":[" ++ t3 ++ "]}")))))
    ["ask", "answer 0", "ensures"]
  expectError "and refused when the interface has no answer, naming the call"
    (txt (runRequest flows "in-ensures" (parse "{\"n\":3}") (some (parse ("{" ++ said 6 ++ "}")))))
    ["ask", "answer 0", "my.twice", "{\"n\":3}"]

  -- An example isn't an answer when its node's ensures can't be evaluated (the review's second finding)
  let unheld ← flowsOf "Tests/data/example-unheld.json"
  expectEq "with no answers, an example whose ensures calls an interface isn't used: the node is unanswered"
    (restOf (runRequest unheld "c" (parse "{\"n\":1}") none)) "{\"input\":{\"n\":1},\"unanswered\":\"ask\"}"
  expectEq "an example of a node that promises nothing an interface answers is still used"
    (restOf (runRequest unheld "plain" (parse "{\"n\":1}") none)) "{\"case\":\"Said\",\"ended\":\"ask2\",\"value\":{\"m\":7}}"
  expectError "the same answer in a file is refused, as before"
    (txt (runRequest unheld "c" (parse "{\"n\":1}") (some (parse "{\"ask\":[{\"in\":{\"n\":1},\"out\":{\"tag\":\"Said\",\"value\":{\"m\":7}}}]}"))))
    ["ask", "my.twice"]

  -- step and judge
  let step := fun (flow node input : String) (answers : Option String) =>
    stepRequest flows flow node (parse input) (answers.map parse)
  expectJson "step: with the answer, a function node gives its output" (step "in-transform" "t" "{\"n\":3}" (some ("{\"my.twice\":[" ++ t3 ++ "]}")))
    "{\"output\":{\"tag\":\"Done\",\"value\":{\"m\":6}},\"edge\":null,\"rest\":{\"ended\":\"t\",\"case\":\"Done\",\"value\":{\"m\":6}},\"next\":[]}"
  expectJson "step: without it, the step rests unanswered and gives no output" (step "in-transform" "t" "{\"n\":3}" none)
    ("{\"output\":null,\"edge\":null,\"rest\":" ++ lacks "my.twice" "t" "{\"n\":3}" ++ ",\"next\":[]}")
  expectJson "step: a guard's call picks the edge" (step "in-guard" "look" "{\"n\":3}" (some "{\"my.even\":[{\"in\":{\"n\":3},\"out\":false}]}"))
    "{\"output\":{\"tag\":\"Seen\",\"value\":{\"n\":3}},\"edge\":\"is-odd\",\"rest\":null,\"next\":[{\"flow\":\"in-guard\",\"node\":\"odd\",\"input\":{\"n\":3}}]}"
  expectJson "step: a guard's call without an answer takes no edge" (step "in-guard" "look" "{\"n\":3}" none)
    ("{\"output\":{\"tag\":\"Seen\",\"value\":{\"n\":3}},\"edge\":null,\"rest\":" ++ lacks "my.even" "look" "{\"n\":3}" ++ ",\"next\":[]}")
  expectJson "step: an each edge's bind without an answer starts nothing"
    (step "in-each-bind" "split" "{\"xs\":[5,6]}" (some "{\"my.twice\":[{\"in\":{\"n\":5},\"out\":10}]}"))
    ("{\"output\":{\"tag\":\"Many\",\"value\":{\"xs\":[5,6]}},\"edge\":\"fan\",\"rest\":" ++ lacks "my.twice" "split" "{\"n\":6}" ++ ",\"next\":[]}")
  expectError "step: answers that don't fit are refused" (txt (step "in-transform" "t" "{\"n\":3}" (some "{\"my.twice\":[{\"in\":{\"n\":3},\"out\":7}]}")))
    ["my.twice", "contract"]
  let judge := fun (m : Nat) (answers : Option String) =>
    judgeRequest flows "in-ensures" "ask" (parse "{\"n\":3}") (parse ("{\"tag\":\"Said\",\"value\":{\"m\":" ++ toString m ++ "}}")) (answers.map parse)
  expectJson "judge: with the answer, an output that keeps the ensures" (judge 6 (some ("{\"my.twice\":[" ++ t3 ++ "]}"))) "{\"ok\":true}"
  match judge 7 (some ("{\"my.twice\":[" ++ t3 ++ "]}")) with
  | .ok j => check "judge: with the answer, an output that breaks it" (has j.compress "\"ok\":false" && has j.compress "ensures")
  | .error e => check s!"judge: with the answer, an output that breaks it ({e})" false
  expectError "judge: without the answer, nothing is judged, and the call is named" (txt (judge 6 none)) ["my.twice", "{\"n\":3}"]

  -- An answer that names its flow
  let corpus ← flowsOf "examples/corpus-check.json"
  let listing := "\"check-corpus\":[{\"in\":{\"corpus\":\"x\"},\"out\":{\"tag\":\"Listed\",\"value\":{\"check\":\"c\",\"items\":[{\"tag\":\"Claim\",\"value\":{\"id\":\"a\"}}]}}}]"
  let claim := fun (key out : String) => "\"" ++ key ++ "\":[{\"in\":{\"id\":\"a\"},\"out\":" ++ out ++ "}]"
  let judged := "{\"tag\":\"Judged\",\"value\":{\"verdict\":{\"tag\":\"Passed\"}}}"
  let failed := "{\"tag\":\"Failed\",\"value\":{\"reason\":\"no\"}}"
  let given := fun (more : List String) => runRequest corpus "corpus-check" (parse "{\"corpus\":\"x\"}") (some (parse ("{" ++ ",".intercalate (listing :: more) ++ "}")))
  let gave := fun (r : Except String Lean.Json) => (txt r).toOption.getD ""
  check "a node's answer under its flow's name and its own" (has (gave (given [claim "check-item/check-claim" judged])) ("\"node\":\"check-claim\",\"out\":" ++ (parse judged).compress))
  check "the names ignore case" (has (gave (given [claim "Check-Item/Check-Claim" judged])) (parse judged).compress)
  let both := [claim "check-claim" failed, claim "check-item/check-claim" judged]
  check "the one that names its flow counts, over one that doesn't"
    ([both, both.reverse].all (fun m => has (gave (given m)) (parse judged).compress && !has (gave (given m)) "\"no\""))
  expectError "a flow that isn't there" (txt (given [claim "nope/check-claim" judged])) ["nope/check-claim", "no flow is called nope"]
  expectError "a node its flow hasn't" (txt (given [claim "corpus-check/check-claim" judged])) ["corpus-check/check-claim", "no node is called check-claim"]
  expectError "an answer that breaks the node's type, by the name it was given" (txt (given [claim "check-item/check-claim" "{\"tag\":\"Nope\"}"]))
    ["check-item/check-claim", "answer 0", "Nope"]
  -- An answer that waits for a call
  match readAnswersSo flows (parse ("{" ++ said 6 ++ "}")) with
  | .error e => check s!"an answer that waits isn't refused ({e})" false
  | .ok (g, lacking) =>
    expectEq "an answer that waits is set aside with its call" (lacking.map (fun l => (l.flow, l.node, l.interface, l.arguments)))
      [("in-ensures", "ask", "my.twice", [.int 3])]
    expectEq "and is no answer yet" (g.answers "in-ensures" "ask" (Value.recordOf [("n", .int 3)])) none
  match readAnswersSo flows (parse ("{" ++ said 6 ++ ",\"my.twice\":[" ++ t3 ++ "]}")) with
  | .error e => check s!"with the call answered it is an answer ({e})" false
  | .ok (g, lacking) =>
    expectEq "with the call answered it is an answer" (lacking.length, (g.answers "in-ensures" "ask" (Value.recordOf [("n", .int 3)])).isSome) (0, true)
  expectError "one that breaks the ensures is refused all the same" ((readAnswersSo flows (parse ("{" ++ said 7 ++ ",\"my.twice\":[" ++ t3 ++ "]}"))).map (·.2.length))
    ["ask", "answer 0", "ensures"]
  -- Names that hold a slash
  let slashed := fun (flow node : String) => ((Lean.Json.parse ("{\"flows\":[{\"name\":\"" ++ flow ++ "\",\"start\":\"" ++ node ++ "\",\"nodes\":[{\"name\":\"" ++ node
    ++ "\",\"kind\":\"effect\",\"in\":\"{ n: Int }\",\"out\":\"| Yes\",\"ends\":[\"Yes\"]}],\"edges\":[]}]}")).bind loadFlows).toOption.getD []
  for (flow, node, key) in [("f", "a/b", "a/b"), ("f", "a/b", "f/a/b"), ("p/q", "k", "p/q/k")] do
    expectEq s!"the node {node} of the flow {flow}, called {key}"
      (restOf (runRequest (slashed flow node) flow (parse "{\"n\":1}") (some (parse ("{\"" ++ key ++ "\":[{\"in\":{\"n\":1},\"out\":{\"tag\":\"Yes\"}}]}")))))
      ("{\"case\":\"Yes\",\"ended\":\"" ++ node ++ "\"}")

end Tests.Answers
