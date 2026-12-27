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

/-- An answer that can't be judged yet: its node's `ensures` calls an interface that has no answer. -/
structure Lacking where
  flow : String
  node : String
  input : Value
  output : Value
  interface : String
  params : Fields
  arguments : List Value
  /-- Why a run refuses it. -/
  why : String

/-- One answer, read by a node's types. It must keep the node's `ensures`, in the world the file's answers make. When
that takes a call the world has no answer for, the answer is `Lacking`. -/
def readAnswer (wd : World) (flow : String) (n : Node) (pair : Json) : Except String (Value × Value ⊕ Lacking) := do
  let ij ← (pair.getObjVal? "in").mapError (fun _ => "in is missing")
  let oj ← (pair.getObjVal? "out").mapError (fun _ => "out is missing")
  let i ← (Value.fromJson n.inTy ij).mapError (fun e => s!"in: {e}")
  let o ← (Value.fromJson (.union n.out) oj).mapError (fun e => s!"out: {e}")
  if ensuresHolds wd n i o then pure (.inl (i, o))
  else
    match n.ensures.bind (firstUnanswered wd [("out", o), ("in", i)]) with
    | some (interface, params, arguments) =>
      let why := s!"the node's ensures calls {interface}, and the answers have none for it: {(lacksJson n.name interface params arguments).compress}"
      pure (.inr { flow, node := n.name, input := i, output := o, interface, params, arguments, why })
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

/-- The nodes an answers file's name is for: each called that, or the one of the flow it names, as `<flow>/<node>`. -/
def nodesNamed (flows : List Flow) (key : String) : Except String (List (Flow × Node)) :=
  let plain := flows.filterMap (fun f => (f.node? key.toLower).map (fun n => (f, n)))
  let parts := key.splitOn "/"
  if !plain.isEmpty || parts.length < 2 then pure plain
  else
    -- A flow's name, or a node's, may hold a slash too, so each place to split it is tried.
    let splits := (List.range (parts.length - 1)).map (fun i => ("/".intercalate (parts.take (i + 1)), "/".intercalate (parts.drop (i + 1))))
    let homes := splits.filterMap (fun (flow, node) => (findFlow flows flow.toLower).map (fun f => (f, node.toLower)))
    match homes.findSome? (fun (f, node) => (f.node? node).map (fun n => (f, n))), homes with
    | some home, _ => pure [home]
    | none, (f, node) :: _ => throw s!"the answers for {key}: no node is called {node} in the flow {f.name}"
    | none, [] => throw s!"the answers for {key}: no flow is called {parts.headD key}"

/-- Answers from a file: an object from a name to a list of `in` and `out` pairs. The name is a node's, or a
provided interface's, whose `in` is an object from each parameter's name to its argument. A node's name may say its
flow, as `<flow>/<node>`, and such an answer counts before one that doesn't. Every answer must be for
a node or an interface that exists, be of its types, and keep the node's `ensures` or the interface's contract. Two
answers of an interface for the same arguments must agree. A mistake is refused, not passed over.

An answer whose node's `ensures` needs a call that has no answer is no mistake. It is given apart, and until
then its question has no answer: a later one doesn't take its place. -/
def readAnswersSo (flows : List Flow) (j : Json) : Except String (Given × List Lacking) := do
  let entries ← match j with
    | .obj kvs => pure kvs.toList
    | _ => throw "the answers: expected an object from a node's name to a list of answers"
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
      if !(← nodesNamed flows key).isEmpty then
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
  -- What each answer says, in order: its output, or nothing yet where it waits.
  let mut plain : List (String × String × Value × Option Value) := []
  let mut exact : List (String × String × Value × Option Value) := []
  let mut lacking : List Lacking := []
  for (key, val) in entries do
    if (callsOf key).isEmpty then
      let homes ← nodesNamed flows key
      if homes.isEmpty then throw s!"the answers: no node or provided interface is called {key}"
      let name := key.toLower
      let mut i := 0
      for pair in ← listOf name val do
        let reads := homes.map (fun (f, n) => (readAnswer wd f.name n pair).map (fun r => (f.name, n.name, r)))
        let fits := reads.filterMap (·.toOption)
        let oks := fits.filterMap (fun (f, n, r) => r.getLeft?.map (fun io => (f, n, io.1, some io.2)))
        let waits := fits.filterMap (fun (_, _, r) => r.getRight?)
        if fits.isEmpty then
          let why := match reads.head? with
            | some (.error e) => e
            | _ => "it fits no node"
          throw s!"the answers for {name}, answer {i}: {why}"
        if oks.isEmpty then
          lacking := lacking ++ waits.map (fun l => { l with why := s!"the answers for {name}, answer {i}: {l.why}" })
        let rows := if oks.isEmpty then waits.map (fun l => (l.flow, l.node, l.input, none)) else oks
        -- A name that is a node's as it stands says no flow.
        if homes.any (fun (_, n) => n.name.toLower == name) then plain := plain ++ rows else exact := exact ++ rows
        i := i + 1
  let found := exact ++ plain
  pure (⟨wd, fun flow node input =>
    (found.find? (fun (f, n, i, _) => f == flow && n == node && i == input)).bind (·.2.2.2)⟩, lacking)

/-- `readAnswersSo`, for a run: an answer that waits for a call is refused, with the call to add. -/
def readAnswers (flows : List Flow) (j : Json) : Except String Given := do
  let (given, lacking) ← readAnswersSo flows j
  match lacking with
  | [] => pure given
  | l :: _ => throw l.why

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
