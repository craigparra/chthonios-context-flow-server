import Flow.Report
/-! What the commands do, apart from reading files and printing. -/
namespace Flow
open Lean (Json)

/-- One answer, read by a node's types. It must keep the node's `ensures`. -/
def readAnswer (n : Node) (pair : Json) : Except String (Value × Value) := do
  let ij ← (pair.getObjVal? "in").mapError (fun _ => "in is missing")
  let oj ← (pair.getObjVal? "out").mapError (fun _ => "out is missing")
  let i ← (Value.fromJson n.inTy ij).mapError (fun e => s!"in: {e}")
  let o ← (Value.fromJson (.union n.out) oj).mapError (fun e => s!"out: {e}")
  if ensuresHolds World.none n i o then pure (i, o) else throw "it breaks the node's ensures"

/-- Answers from a file: an object from a node's name to a list of `in` and `out` pairs. Every answer must be for a
node that exists, be of its types and keep its `ensures`. A mistake is refused, not passed over. -/
def readAnswers (flows : List Flow) (j : Json) : Except String Answers := do
  let entries ← match j with
    | .obj kvs => pure kvs.toList
    | _ => throw "the answers: expected an object from a node's name to a list of answers"
  let mut table : List (String × String × Value × Value) := []
  for (key, val) in entries do
    let name := key.toLower
    let homes := flows.filterMap (fun f => (f.node? name).map (fun n => (f, n)))
    if homes.isEmpty then throw s!"the answers: no node is called {key}"
    let pairs ← match val with
      | .arr ps => pure ps.toList
      | _ => throw s!"the answers for {name}: expected a list"
    let mut i := 0
    for pair in pairs do
      let reads : List (Except String (String × String × Value × Value)) :=
        homes.map (fun (home : Flow × Node) => (readAnswer home.2 pair).map (fun io => (home.1.name, name, io.1, io.2)))
      let oks := reads.filterMap (·.toOption)
      if oks.isEmpty then
        let why := match reads.head? with
          | some (.error e) => e
          | _ => "it fits no node"
        throw s!"the answers for {name}, answer {i}: {why}"
      table := table ++ oks
      i := i + 1
  let found := table
  pure (fun flow node input =>
    found.findSome? (fun (f, n, i, o) => if f == flow && n == node && i == input then some o else none))

/-- Stops at a file with faults: the theorems say nothing about it. -/
def noFaults (flows : List Flow) : Except String Unit :=
  let faults := flows.flatMap (fun g => (faultsOf flows g).map (fun x => s!"flow {g.name}, {x.subject}: {x.message}"))
  if faults.isEmpty then pure ()
  else throw ("the file has faults, so nothing in it is run:\n  " ++ "\n  ".intercalate faults)

def flowCalled (flows : List Flow) (name : String) : Except String Flow :=
  match findFlow flows name.toLower with
  | some f => pure f
  | none => throw s!"no flow is called {name}. The flows are {", ".intercalate (flows.map (·.name))}"

def nodeCalled (f : Flow) (name : String) : Except String Node :=
  match f.node? name.toLower with
  | some n => pure n
  | none => throw s!"flow {f.name}: no node is called {name}. The nodes are {", ".intercalate (f.nodes.map (·.name))}"

def readInput (n : Node) (input : Json) : Except String Value :=
  (Value.fromJson n.inTy input).mapError (fun e => s!"the input: {e}")

/-- Runs the flow called `flowName` on `input`, and gives the run as JSON. -/
def runRequest (flows : List Flow) (flowName : String) (input : Json) (answers : Option Json) : Except String Json := do
  noFaults flows
  let f ← flowCalled flows flowName
  let start ← match f.node? f.start with
    | some s => pure s
    | none => throw s!"flow {f.name}: the start node {f.start} doesn't exist"
  let v ← readInput start input
  let ans ← match answers with
    | none => pure (exampleAnswers flows)
    | some j => readAnswers flows j
  pure (Run.toJson flows (exec World.none flows f ans v (fuel flows f)))

/-- One step of a function node: its output, the edge it takes, and each node that starts next with its input.

It is `follow`, the step that `exec` takes, with a continuation that records where the run would go and goes no
further. A step knows nothing of the steps before it, so each bounded edge has all its uses left. -/
def stepRequest (flows : List Flow) (flowName nodeName : String) (input : Json) : Except String Json := do
  noFaults flows
  let f ← flowCalled flows flowName
  let n ← nodeCalled f nodeName
  let tr ← match n.kind, n.transform with
    | .function, some tr => pure tr
    | _, _ => throw s!"the node {n.name} isn't a function, so it can't be stepped"
  let i ← readInput n input
  let v ← match eval World.none [("in", i)] tr with
    | some v => pure v
    | none => throw s!"the node {n.name}: the transform is stuck"
  let goes (flow node : String) (w : Value) : Run := ⟨[⟨flow, node, w, none, none⟩], .handedOff node w⟩
  let r := follow World.none flows (fun g w => goes g.name g.start w) (fun dst w _ => goes f.name dst w)
    f n n.name i (fullBudget f) v []
  let edge := r.visits.head?.bind (·.edge)
  let after := r.visits.drop 1
  -- `follow` goes on to the gathering node after an `each` edge's elements. That node starts once they finish, so it
  -- is next only when there are none.
  let gathers := (edge.bind (fun name => f.edges.find? (·.name == name))).any (·.each.isSome)
  let next := if gathers && after.length > 1 then after.dropLast else after
  let start (x : Visit) : Json := Json.mkObj ([("flow", .str x.flow), ("node", .str x.node)]
    ++ ((nodeOf flows x.flow x.node).map (fun m => ("input", x.input.toJson m.inTy))).toList)
  pure (Json.mkObj [
    ("output", v.toJson (.union n.outW)),
    ("edge", (edge.map Json.str).getD .null),
    ("rest", if after.isEmpty then r.rest.toJson flows f.name else .null),
    ("next", Json.arr (next.map start).toArray)])

/-- Whether `output` is one the node may give for `input`: it has the node's type and keeps its `ensures`. -/
def judgeRequest (flows : List Flow) (flowName nodeName : String) (input output : Json) : Except String Json := do
  noFaults flows
  let f ← flowCalled flows flowName
  let n ← nodeCalled f nodeName
  if n.kind = .handoff then throw s!"the node {n.name} is a handoff, so it gives no output to judge"
  let i ← readInput n input
  let no (reason : String) := Json.mkObj [("ok", .bool false), ("reason", .str reason)]
  match Value.fromJson (.union n.outW) output with
  | .error e => pure (no s!"the output isn't of the node's type: {e}")
  | .ok o =>
    if ensuresHolds World.none n i o then pure (Json.mkObj [("ok", .bool true)])
    else pure (no s!"the output breaks the node's ensures: {n.ensuresText}")

end Flow
