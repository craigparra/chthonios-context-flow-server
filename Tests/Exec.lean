import Tests.Harness
import Flow.Graph
import Flow.Structure
import Flow.Exec
import Flow.Report
open Tests Flow

namespace Tests.Exec

def loadText (text : String) : List Flow.Flow :=
  ((Lean.Json.parse text).bind loadFlows).toOption.getD []

def val (t : Ty) (json : String) : Value :=
  ((Lean.Json.parse json).bind (Value.fromJson t)).toOption.getD (.bool false)

def inputOf (flows : List Flow.Flow) (flow : String) (json : String) : Value :=
  match (findFlow flows flow).bind (fun f => f.node? f.start) with
  | some n => val n.inTy json
  | none => .bool false

def restName : Rest → String
  | .ended n tag _ => s!"ended {n} {tag}"
  | .handedOff n _ => s!"handedOff {n}"
  | .waiting n => s!"waiting {n}"
  | .unanswered n _ => s!"unanswered {n}"
  | .unansweredCall n interface _ _ => s!"unanswered {interface} at {n}"
  | .noEdge n _ _ => s!"noEdge {n}"
  | .broken n why => s!"broken {n}: {why}"
  | .outOfFuel => "outOfFuel"

def go (flows : List Flow.Flow) (flow : String) (answers : Answers) (input : String) : Run :=
  match findFlow flows flow with
  | some f => exec World.none flows f answers (inputOf flows flow input) (fuel flows f)
  | none => ⟨[], .broken flow "no such flow"⟩

def visitsOf (r : Run) (node : String) : List Visit := r.visits.filter (·.node == node)

def bounded : String := "{\"flows\": [{\"name\": \"retry\", \"start\": \"try\", \"nodes\": [
  {\"name\": \"try\", \"kind\": \"function\", \"in\": \"{ n: Int }\", \"out\": \"| Again { n: Int }\", \"transform\": \"Again { n: in.n + 1 }\"},
  {\"name\": \"give-up\", \"kind\": \"handoff\", \"in\": \"{ n: Int }\"}],
  \"edges\": [{\"name\": \"again\", \"from\": \"try\", \"case\": \"Again\", \"to\": \"try\", \"bind\": \"out\", \"bound\": 2, \"otherwise\": \"give-up\"}]}]}"

def nested : String := "{\"flows\": [
  {\"name\": \"inner\", \"start\": \"double\", \"nodes\": [
    {\"name\": \"double\", \"kind\": \"function\", \"in\": \"{ n: Int }\", \"out\": \"| Done { n: Int }\", \"ends\": [\"Done\"], \"transform\": \"Done { n: in.n * 2 }\"}], \"edges\": []},
  {\"name\": \"outer\", \"start\": \"call\", \"nodes\": [
    {\"name\": \"call\", \"kind\": \"flow\", \"flow\": \"inner\", \"in\": \"{ n: Int }\", \"out\": \"| Done { n: Int }\"},
    {\"name\": \"show\", \"kind\": \"handoff\", \"in\": \"{ n: Int }\"}],
   \"edges\": [{\"name\": \"shown\", \"from\": \"call\", \"case\": \"Done\", \"to\": \"show\", \"bind\": \"out\"}]}]}"

def run : IO Unit := do
  let text ← IO.FS.readFile "examples/corpus-check.json"
  let flows := loadText text
  let ex := exampleAnswers World.none flows
  let r := go flows "corpus-check" ex "{\"corpus\": \"handbook\"}"
  expectEq "the handbook check is handed to report" (restName r.rest) "handedOff report"
  expectEq "check-completion is visited once" (visitsOf r "check-completion").length 1
  let itemTy := Ty.cases [("Judged", Ty.recordOf [("verdict", Ty.cases [("Passed", Ty.unit), ("Failed", Ty.unit), ("Unsure", Ty.unit)])]),
    ("Failed", Ty.recordOf [("reason", .text)])]
  let passed := Value.some (.tag "Judged" (Value.recordOf [("verdict", Value.tag0 "Passed")]))
  expectEq "with both places filled"
    ((visitsOf r "check-completion").head?.bind (fun v => match v.input with
      | .record fs => fs.find? "results"
      | _ => none))
    (some (Value.listOf [passed, passed]))
  check "the item type is as the test expects" (hasType (.tag "Failed" (Value.recordOf [("reason", .text "x")])) itemTy)
  expectEq "both items were run" ((visitsOf r "check-claim").length, (visitsOf r "check-unit").length) (1, 1)

  let noUnit : Answers := fun f n i => if n == "check-unit" then none else ex f n i
  let r2 := go flows "corpus-check" noUnit "{\"corpus\": \"handbook\"}"
  expectEq "with one item unanswered it waits" (restName r2.rest) "waiting check-completion"

  let r3 := go flows "corpus-check" ex "{\"corpus\": \"missing\"}"
  expectEq "a failed listing goes where its edge says" (restName r3.rest) "handedOff report-failure"

  let r4 := go flows "corpus-check" ex "{\"corpus\": \"empty\"}"
  expectEq "an empty check gathers at once" (visitsOf r4 "check-completion").length 1
  expectEq "and is reported as nothing checked" (restName r4.rest) "handedOff report-failure"

  let r5 := go flows "corpus-check" (fun _ _ _ => none) "{\"corpus\": \"handbook\"}"
  expectEq "with no answers it stops at the first effect" (restName r5.rest) "unanswered check-corpus"

  let b := loadText bounded
  expectEq "the bounded flow passes the checker" ((b.flatMap (faultsOf b)).map (·.message)) []
  let rb := go b "retry" (fun _ _ _ => none) "{\"n\": 0}"
  expectEq "a bound of 2 lets the edge be taken twice" (visitsOf rb "try").length 3
  match rb.rest with
  | .handedOff "give-up" v => expectEq "then the run goes to otherwise" v (Value.recordOf [("n", .int 3)])
  | other => expectEq "then the run goes to otherwise" (restName other) "handedOff give-up"

  let n := loadText nested
  expectEq "the nested flows pass the checker" ((n.flatMap (faultsOf n)).map (·.message)) []
  let rn := go n "outer" (fun _ _ _ => none) "{\"n\": 4}"
  match rn.rest with
  | .handedOff "show" v => expectEq "a flow node gives what the inner flow ended with" v (Value.recordOf [("n", .int 8)])
  | other => expectEq "a flow node gives what the inner flow ended with" (restName other) "handedOff show"
  expectEq "the inner flow's visits are in the trace" (rn.visits.map (fun v => s!"{v.flow}/{v.node}")) ["outer/call", "inner/double", "outer/show"]

  match findFlow flows "corpus-check" with
  | none => check "corpus-check exists" false
  | some f =>
    match f.node? "check-completion" with
    | none => check "check-completion exists" false
    | some cc =>
      let waitIn := val cc.inTy "{\"from\": {\"check\": \"c1\", \"items\": []}, \"results\": [null]}"
      expectEq "stepNode: a gathering node with an empty place waits" (stepNode World.none f "check-completion" waitIn)
        (some (Value.tag0 "Wait", none))
      let fullIn := val cc.inTy "{\"from\": {\"check\": \"c1\", \"items\": []}, \"results\": []}"
      expectEq "stepNode: with every place filled it takes its edge" (stepNode World.none f "check-completion" fullIn)
        (some (.tag "Summarise" (Value.recordOf [("name", .text "c1-final")]), some "summarise"))
      expectEq "stepNode refuses a node that isn't a function" (stepNode World.none f "check-corpus" (.bool true)) none

  let listed (items : String) : Answers := fun f n i =>
    if n == "check-corpus" then
      (findFlow flows "corpus-check").bind (fun fl => fl.node? "check-corpus") |>.map (fun cn =>
        val (.union cn.out) ("{\"tag\": \"Listed\", \"value\": {\"check\": \"c1\", \"items\": [" ++ items ++ "]}}"))
    else ex f n i
  let a := "{\"tag\": \"Claim\", \"value\": {\"id\": \"claim-2\"}}"
  let u := "{\"tag\": \"Unit\", \"value\": {\"id\": \"unit-1\"}}"
  let fwd := go flows "corpus-check" (listed (a ++ ", " ++ u)) "{\"corpus\": \"x\"}"
  let rev := go flows "corpus-check" (listed (u ++ ", " ++ a)) "{\"corpus\": \"x\"}"
  let placesOf (r : Run) : List Value :=
    match (visitsOf r "check-completion").head?.map (fun (v : Visit) => v.input) with
    | some (Value.record fs) => match fs.find? "results" with
      | some (Value.list vs) => vs.toList
      | _ => []
    | _ => []
  expectEq "the items in the other order give the same rest" (restName rev.rest) (restName fwd.rest)
  expectEq "and the same places, in the other order" (placesOf rev) (placesOf fwd).reverse
  check "and the two places differ, so the test means something" ((placesOf fwd).length == 2 && (placesOf fwd) != (placesOf fwd).reverse)

  let j := Run.toJson flows r
  expectEq "a run as JSON: where it rests" ((j.getObjVal? "rest").bind (·.getObjValAs? String "handedOff")).toOption (some "report")
  expectEq "a run as JSON: the handoff's input, by its type"
    (((j.getObjVal? "rest").bind (·.getObjVal? "input")).toOption.map (·.compress)) (some "{\"failed\":0,\"passed\":2}")
  expectEq "a run as JSON: one entry for each visit"
    ((j.getObjValAs? (Array Lean.Json) "visits").toOption.map (·.size)) (some r.visits.length)
  expectEq "a run as JSON: a visit names its flow, node and edge"
    (((j.getObjValAs? (Array Lean.Json) "visits").toOption.bind (·[0]?)).map (fun (v : Lean.Json) =>
      ((v.getObjValAs? String "flow").toOption, (v.getObjValAs? String "node").toOption, (v.getObjValAs? String "edge").toOption)))
    (some (some "corpus-check", some "check-corpus", some "split"))
  expectEq "a waiting run as JSON" (((Run.toJson flows r2).getObjVal? "rest").toOption.map (·.compress))
    (some "{\"waiting\":\"check-completion\"}")

  let low := match findFlow flows "corpus-check" with
    | some f => exec World.none flows f ex (inputOf flows "corpus-check" "{\"corpus\": \"handbook\"}") 2
    | none => ⟨[], .outOfFuel⟩
  expectEq "too little fuel is reported, not hidden" (restName low.rest) "outOfFuel"

end Tests.Exec
