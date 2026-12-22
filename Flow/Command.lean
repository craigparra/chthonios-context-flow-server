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
  if ensuresHolds n i o then pure (i, o) else throw "it breaks the node's ensures"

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

/-- Runs the flow called `flowName` on `input`, and gives the run as JSON. A file with faults isn't run: the
theorems say nothing about it. -/
def runRequest (flows : List Flow) (flowName : String) (input : Json) (answers : Option Json) : Except String Json := do
  let faults := flows.flatMap (fun g => (faultsOf flows g).map (fun x => s!"flow {g.name}, {x.subject}: {x.message}"))
  if !faults.isEmpty then
    throw ("the file has faults, so nothing in it is run:\n  " ++ "\n  ".intercalate faults)
  let f ← match findFlow flows flowName.toLower with
    | some f => pure f
    | none => throw s!"no flow is called {flowName}. The flows are {", ".intercalate (flows.map (·.name))}"
  let start ← match f.node? f.start with
    | some s => pure s
    | none => throw s!"flow {f.name}: the start node {f.start} doesn't exist"
  let v ← (Value.fromJson start.inTy input).mapError (fun e => s!"the input: {e}")
  let ans ← match answers with
    | none => pure (exampleAnswers flows)
    | some j => readAnswers flows j
  pure (Run.toJson flows (exec flows f ans v (fuel flows f)))

end Flow
