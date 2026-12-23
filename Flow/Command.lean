import Flow.Report
/-! What the commands do, apart from reading files and printing. -/
namespace Flow
open Lean (Json)

/-- What a run is given: what each provided interface answers, and what each effect node answers. -/
structure Given where
  world : World
  answers : Answers

/-- What to add to the answers for a call: the interface, the node that needed it, and the arguments. -/
def lacksJson (node interface : String) (params : Fields) (arguments : List Value) : Json :=
  (Rest.unansweredCall node interface params arguments).toJson [] ""

/-- One answer, read by a node's types. It must keep the node's `ensures`, in the world the file's answers make. -/
def readAnswer (wd : World) (n : Node) (pair : Json) : Except String (Value × Value) := do
  let ij ← (pair.getObjVal? "in").mapError (fun _ => "in is missing")
  let oj ← (pair.getObjVal? "out").mapError (fun _ => "out is missing")
  let i ← (Value.fromJson n.inTy ij).mapError (fun e => s!"in: {e}")
  let o ← (Value.fromJson (.union n.out) oj).mapError (fun e => s!"out: {e}")
  if ensuresHolds wd n i o then pure (i, o)
  else
    match n.ensures.bind (firstUnanswered wd [("out", o), ("in", i)]) with
    | some (interface, params, arguments) =>
      throw s!"the node's ensures calls {interface}, and the answers have none for it: {(lacksJson n.name interface params arguments).compress}"
    | none => throw "it breaks the node's ensures"

/-- One answer of a provided interface, read by its signature: the arguments, in the parameters' order, and the
result. It must keep the interface's contract. -/
def readCall (d : Provided) (pair : Json) : Except String (List Value × Value) := do
  let ij ← (pair.getObjVal? "in").mapError (fun _ => "in is missing")
  let oj ← (pair.getObjVal? "out").mapError (fun _ => "out is missing")
  let i ← (Value.fromJson (.record d.params) ij).mapError (fun e => s!"in: {e}")
  let o ← (Value.fromJson d.res oj).mapError (fun e => s!"out: {e}")
  let arguments ← match i with
    | .record fs => pure (d.params.toList.filterMap (fun (name, _) => fs.find? name))
    | _ => throw "in: expected an object from each parameter's name to its argument"
  match d.contract? with
  | some c =>
    if givesTrue World.none (("out", o) :: bindParams c.params arguments) c.ens then pure (arguments, o)
    else throw s!"it breaks the interface's contract: {d.ensuresText}"
  | none => pure (arguments, o)

/-- Answers from a file: an object from a name to a list of `in` and `out` pairs. The name is a node's, or a
provided interface's, whose `in` is an object from each parameter's name to its argument. Every answer must be for
a node or an interface that exists, be of its types, and keep the node's `ensures` or the interface's contract. Two
answers of an interface for the same arguments must agree. A mistake is refused, not passed over. -/
def readAnswers (flows : List Flow) (j : Json) : Except String Given := do
  let entries ← match j with
    | .obj kvs => pure kvs.toList
    | _ => throw "the answers: expected an object from a node's name to a list of answers"
  let nodesOf := fun (key : String) => flows.filterMap (fun f => (f.node? key.toLower).map (fun n => (f, n)))
  -- One name may have a signature in each flow, so an answer is read by each that it fits.
  let callsOf := fun (key : String) =>
    (flows.flatMap (fun f => f.provided.filter (·.name == key))).foldl
      (fun (found : List Provided) d => if found.any (fun x => x.params == d.params && x.res == d.res) then found else found ++ [d]) []
  let listOf := fun (name : String) (val : Json) => match val with
    | .arr ps => pure ps.toList
    | _ => throw s!"the answers for {name}: expected a list"
  -- The interfaces first: a node's `ensures` may call one.
  let mut calls : List (String × Fields × Ty × List Value × Value) := []
  for (key, val) in entries do
    let decls := callsOf key
    if !decls.isEmpty then
      if !(nodesOf key).isEmpty then
        throw s!"the answers: {key} is both a node and a provided interface, so its answers could be for either"
      let mut i := 0
      for pair in ← listOf key val do
        let reads := decls.map (fun d => (readCall d pair).map (fun io => (d.name, d.params, d.res, io.1, io.2)))
        let oks := reads.filterMap (·.toOption)
        if oks.isEmpty then
          let why := match reads.head? with
            | some (.error e) => e
            | _ => "it fits no interface"
          throw s!"the answers for {key}, answer {i}: {why}"
        for (name, params, res, arguments, out) in oks do
          if calls.any (fun (n, ps, r, given, v) => n == name && ps == params && r == res && given == arguments && v != out) then
            throw s!"the answers for {key}, answer {i}: an earlier answer for the same arguments gives a different result"
        calls := calls ++ oks
        i := i + 1
  let wd := World.ofTable calls
  let mut table : List (String × String × Value × Value) := []
  for (key, val) in entries do
    if (callsOf key).isEmpty then
      let name := key.toLower
      let homes := nodesOf key
      if homes.isEmpty then throw s!"the answers: no node or provided interface is called {key}"
      let mut i := 0
      for pair in ← listOf name val do
        let reads : List (Except String (String × String × Value × Value)) :=
          homes.map (fun (home : Flow × Node) => (readAnswer wd home.2 pair).map (fun io => (home.1.name, name, io.1, io.2)))
        let oks := reads.filterMap (·.toOption)
        if oks.isEmpty then
          let why := match reads.head? with
            | some (.error e) => e
            | _ => "it fits no node"
          throw s!"the answers for {name}, answer {i}: {why}"
        table := table ++ oks
        i := i + 1
  let found := table
  pure ⟨wd, fun flow node input =>
    found.findSome? (fun (f, n, i, o) => if f == flow && n == node && i == input then some o else none)⟩

/-- What a request is given: the answers in a file, or none. -/
def givenOf (flows : List Flow) (answers : Option Json) (otherwise : Answers) : Except String Given :=
  match answers with
  | none => pure ⟨World.none, otherwise⟩
  | some j => readAnswers flows j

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
  let given ← givenOf flows answers (exampleAnswers World.none flows)
  pure (Run.toJson flows (exec given.world flows f given.answers v (fuel flows f)))

/-- One step of a function node: its output, the edge it takes, and each node that starts next with its input.

It is `follow`, the step that `exec` takes, with a continuation that records where the run would go and goes no
further. A step knows nothing of the steps before it, so each bounded edge has all its uses left.

`answers` gives what the provided interfaces answer. A step that needs one it lacks rests `unanswered`, with the call
to add, and starts nothing. -/
def stepRequest (flows : List Flow) (flowName nodeName : String) (input : Json) (answers : Option Json := none) :
    Except String Json := do
  noFaults flows
  let f ← flowCalled flows flowName
  let n ← nodeCalled f nodeName
  let tr ← match n.kind, n.transform with
    | .function, some tr => pure tr
    | _, _ => throw s!"the node {n.name} isn't a function, so it can't be stepped"
  let i ← readInput n input
  let wd := (← givenOf flows answers (fun _ _ _ => none)).world
  let lacking (output edge rest : Json) : Json :=
    Json.mkObj [("output", output), ("edge", edge), ("rest", rest), ("next", Json.arr #[])]
  match eval wd [("in", i)] tr, stuckAt wd n.name [("in", i)] tr "" with
  | none, .unansweredCall node interface params arguments =>
    pure (lacking .null .null (lacksJson node interface params arguments))
  | none, _ => throw s!"the node {n.name}: the transform is stuck"
  | some v, _ =>
  let goes (flow node : String) (w : Value) : Run := ⟨[⟨flow, node, w, none, none⟩], .handedOff node w⟩
  let r := follow wd flows (fun g w => goes g.name g.start w) (fun dst w _ => goes f.name dst w)
    f n n.name i (fullBudget f) v []
  let edge := r.visits.head?.bind (·.edge)
  let after := r.visits.drop 1
  -- `follow` goes on to the gathering node after an `each` edge's elements. That node starts once they finish, so it
  -- is next only when there are none.
  let gathers := (edge.bind (fun name => f.edges.find? (·.name == name))).any (·.each.isSome)
  let next := if gathers && after.length > 1 then after.dropLast else after
  let start (x : Visit) : Json := Json.mkObj ([("flow", .str x.flow), ("node", .str x.node)]
    ++ ((nodeOf flows x.flow x.node).map (fun m => ("input", x.input.toJson m.inTy))).toList)
  if let .unansweredCall _ _ _ _ := r.rest then
    pure (lacking (v.toJson (.union n.outW)) ((edge.map Json.str).getD .null) (r.rest.toJson flows f.name))
  else pure (Json.mkObj [
    ("output", v.toJson (.union n.outW)),
    ("edge", (edge.map Json.str).getD .null),
    ("rest", if after.isEmpty then r.rest.toJson flows f.name else .null),
    ("next", Json.arr (next.map start).toArray)])

/-- Whether `output` is one the node may give for `input`: it has the node's type and keeps its `ensures`.

`answers` gives what the provided interfaces answer. When the `ensures` needs one it lacks, nothing is judged: the
request fails, and says which call to add. -/
def judgeRequest (flows : List Flow) (flowName nodeName : String) (input output : Json) (answers : Option Json := none) :
    Except String Json := do
  noFaults flows
  let f ← flowCalled flows flowName
  let n ← nodeCalled f nodeName
  if n.kind = .handoff then throw s!"the node {n.name} is a handoff, so it gives no output to judge"
  let i ← readInput n input
  let wd := (← givenOf flows answers (fun _ _ _ => none)).world
  let no (reason : String) := Json.mkObj [("ok", .bool false), ("reason", .str reason)]
  match Value.fromJson (.union n.outW) output with
  | .error e => pure (no s!"the output isn't of the node's type: {e}")
  | .ok o =>
    if ensuresHolds wd n i o then pure (Json.mkObj [("ok", .bool true)])
    else if let some (interface, params, arguments) := n.ensures.bind (firstUnanswered wd [("out", o), ("in", i)]) then
      throw s!"the node {n.name}: its ensures calls {interface}, and the answers have none for it: {(lacksJson n.name interface params arguments).compress}"
    else pure (no s!"the output breaks the node's ensures: {n.ensuresText}")

end Flow
