import Flow.Trace
import Flow.Command
import Flow.Schema
/-!
What `flow trace` prints: a run to watch.

The visits and where they rest are `trace`'s, which `trace_erase` proves are the run's. The rest is worked out from
them here: what each guard gave, where the run went next, and every answer it waits for.
-/
namespace Flow
open Lean (Json)

/-- What each edge that leaves on the output's case gave: whether its guard held, or `null` where it is stuck. A case
that ends the run, and `Wait`, take no edge. -/
def Visit.guards (wd : World) (flows : List Flow) (v : Visit) : List Json :=
  match findFlow flows v.flow, nodeOf flows v.flow v.node, v.output with
  | some f, some n, some (.tag tag payload) =>
    if n.ends.contains tag || (n.gathers.isSome && tag == "Wait") then []
    else (f.edges.filter (fun e => e.src == v.node && e.onCase == tag)).map (fun e =>
      Json.mkObj [("edge", .str e.name),
        ("holds", ((guardHolds wd [("out", payload), ("in", v.input)] e).map Json.bool).getD .null)])
  | _, _, _ => []

/-- Each visit with the node of the next in the same run of the same flow. -/
def withNext (visits : List TVisit) : List (TVisit × Option String) :=
  (visits.foldr (fun v (done, next) =>
    let run := s!"{v.parent.getD ""}#{(v.element.map toString).getD ""}"
    ((v, next.get? run) :: done, next.insert run v.visit.node)) (([] : List (TVisit × Option String)), (∅ : Std.TreeMap String String))).1

def TVisit.toJson (wd : World) (flows : List Flow) (v : TVisit) (next : Option String) : Json :=
  let guards := v.visit.guards wd flows
  (v.visit.toJson flows).mergeObj (Json.mkObj ([("id", Json.str v.id)]
    ++ (v.parent.map (fun p => ("parent", Json.str p))).toList
    ++ (v.element.map (fun k => ("element", Json.num k))).toList
    ++ (if guards.isEmpty then [] else [("guards", Json.arr guards.toArray)])
    ++ (v.left.map (fun n => ("bound", Json.mkObj [("left", Json.num n), ("otherwise", .bool (n == 0))]))).toList
    ++ (next.map (fun n => ("to", Json.str n))).toList))

/-- A question the run waits on: a node with an input, and the visits that ask it. -/
structure Asked where
  flow : String
  node : Node
  input : Value
  visits : List String

/-- Each question no answer was given for, once, in the order they were first asked. -/
def askedIn (flows : List Flow) (visits : List TVisit) : List Asked :=
  visits.foldl (fun asked v =>
    match v.visit.output, nodeOf flows v.visit.flow v.visit.node with
    | none, some n =>
      if n.kind != .effect && n.kind != .relation then asked
      else
        let same := fun (a : Asked) => a.flow == v.visit.flow && a.node.name == n.name && a.input == v.visit.input
        if asked.any same then asked.map (fun a => if same a then { a with visits := a.visits ++ [v.id] } else a)
        else asked ++ [⟨v.visit.flow, n, v.visit.input, [v.id]⟩]
    | _, _ => asked) []

def Asked.key (a : Asked) : String := s!"{a.flow}/{a.node.name}"

def Asked.toJson (a : Asked) (offered : Option Value) : Json :=
  let out := Ty.union a.node.out
  Json.mkObj ([("key", Json.str a.key), ("flow", .str a.flow), ("node", .str a.node.name),
      ("visits", .arr (a.visits.map Json.str).toArray), ("in", a.input.toJson a.node.inTy), ("answer", tySchema inPlace out),
      ("examples", .arr ((a.node.examples.filter (·.1 == a.input)).map (fun ex => ex.2.toJson out)).toArray)]
    ++ (offered.map (fun o => ("given", o.toJson out))).toList)

/-- A call no answer was given for. `asks` is the node whose `ensures` needs it, when that is why. -/
def callJson (flows : List Flow) (flow node interface : String) (params : Fields) (arguments : List Value) (visits : List String)
    (asks : Option String) : Json :=
  let res := ((findFlow flows flow).bind (fun f => f.provided.find? (fun d => d.name == interface && d.params == params))).map (·.res)
  Json.mkObj ([("key", Json.str interface), ("interface", .str interface), ("flow", .str flow), ("node", .str node),
      ("visits", .arr (visits.map Json.str).toArray), ("in", argumentsJson params arguments)]
    ++ (res.map (fun t => ("answer", tySchema inPlace t))).toList ++ (asks.map (fun k => ("for", Json.str k))).toList)

/-- Every answer the run waits for: each question, after the call its answer waits for, and then the call that stopped
the run. -/
def pendingIn (flows : List Flow) (t : Trace) (lacking : List Lacking) : List Json :=
  (askedIn flows t.visits).flatMap (fun a =>
    match lacking.find? (fun l => l.flow == a.flow && l.node == a.node.name && l.input == a.input) with
    | some l => [callJson flows a.flow l.node l.interface l.params l.arguments a.visits (some a.key), a.toJson (some l.output)]
    | none => [a.toJson none])
  ++ (match t.rest with
      | .unansweredCall node interface params arguments =>
        let flow := ((t.visits.find? (·.id == t.at_)).map (·.visit.flow)).getD ""
        [callJson flows flow node interface params arguments [t.at_] none]
      | _ => [])

/-- Runs the flow called `flowName` on `input`, and gives the run to watch. `graph` is the digest of the file the flows
were read from. No example is used as an answer. -/
def traceRequest (flows : List Flow) (graph flowName : String) (input : Json) (answers : Option Json) : Except String Json := do
  noFaults flows
  let f ← flowCalled flows flowName
  let v ← readInput (← nodeCalled f f.start) input
  let (given, lacking) ← match answers with
    | none => pure (⟨World.none, fun _ _ _ => none⟩, [])
    | some j => readAnswersSo flows j
  let t := trace given.world flows f given.answers v (fuel flows f)
  pure (Json.mkObj [("graph", .str graph),
    ("visits", .arr ((withNext t.visits).map (fun (v, next) => v.toJson given.world flows next)).toArray),
    ("rest", ((t.erase.toJson flows).getObjVal? "rest").toOption.getD .null), ("at", .str t.at_),
    ("pending", .arr (pendingIn flows t lacking).toArray)])

end Flow
