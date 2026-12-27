import Emit.Answers
import Emit.Binding
import Emit.Graph
/-!
What a node's body must do, held to the node: the examples a binding names for a node are of the node's types, and
an output they ask for keeps the node's contract. A package is not written from examples that don't.
-/
namespace Emit
open Flow
open Lean (Json)

private def kindWord (n : Node) : String :=
  match n.kind with
  | .function => "function"
  | .handoff => "handoff"
  | .flow => "flow"
  | .relation => "relation"
  | .effect => "effect"

/-- An example as Lean reads it: the input, and the output, `none` where the body must give no answer. -/
structure ReadExample where
  name : String
  input : Value
  out : Option Value
  shown : Bool

/-- The flow and the node a key of `judgedBy` names: a node of the bound flow, or `<flow>/<node>`. -/
def exampleNode (emitted : List Flow) (top : Flow) (key : String) : Except String (Flow × Node) := do
  let (flow, node) := match key.toLower.splitOn "/" with
    | [flow, node] => (flow, node)
    | _ => (top.name.toLower, key.toLower)
  let writable := emitted.flatMap (fun f => (f.nodes.filter isSupplied).map (fun n =>
    if f.name == top.name then n.name else s!"{f.name}/{n.name}"))
  match (emitted.find? (·.name.toLower == flow)).bind (fun f => (f.nodes.find? (·.name.toLower == node)).map (fun n => (f, n))) with
  | none => throw s!"the binding: judgedBy: there is no node {key}. The nodes with a body are {", ".intercalate writable}"
  | some (f, n) =>
    if !isSupplied n then
      throw s!"the binding: judgedBy: {key} is a {kindWord n} node, which has no body to judge. The nodes with a body are {", ".intercalate writable}"
    pure (f, n)

/-- The examples of one node, read as the node's types. An output's contract is judged where Lean can: an `ensures`
that calls an interface has no answer here, and the package's own test holds a body to it. -/
def readExamplesOf (f : Flow) (n : Node) (key : String) (e : Examples) : Except String (List ReadExample) := do
  let what := s!"the examples {e.name}"
  if e.flow.toLower != f.name.toLower || e.node.toLower != n.name.toLower then
    throw s!"{what} are for {e.node.toLower} of {e.flow.toLower}, and the binding names them at {key.toLower}, which is {n.name} of {f.name}"
  if e.examples.isEmpty then throw s!"{what} have no example. Give at least one input with the output the body must give"
  let read ← e.examples.mapM (fun x => do
    let input ← match Value.fromJson n.inTy x.input with
      | .ok v => pure v
      | .error why => throw s!"{what}: the example {x.name}: its in isn't an input of {n.name}: {why}"
    let out ← match x.out with
      | .null => pure none
      | j => match Value.fromJson (.union n.outW) j with
        | .ok v => pure (some v)
        | .error why => throw s!"{what}: the example {x.name}: its out isn't an output of {n.name}: {why}"
    if let some o := out then
      if !callsAny n.ensures.toList && !ensuresHolds World.none n input o then
        throw s!"{what}: the example {x.name}: its out breaks what {n.name} ensures, so no body may give it"
    pure ({ name := x.name, input, out, shown := x.shown } : ReadExample))
  for x in read do
    if let some y := read.find? (fun y => y.name != x.name && y.input == x.input) then
      throw s!"{what}: the examples {x.name} and {y.name} have the same input. A body gives one output for an input"
  pure read

/-- Every node's examples, held to its node. -/
def checkExamples (emitted : List Flow) (top : Flow) (b : Binding) : Except String Unit := do
  for (key, e) in b.examples do
    let (f, n) ← exampleNode emitted top key
    let _ ← readExamplesOf f n key e

end Emit
