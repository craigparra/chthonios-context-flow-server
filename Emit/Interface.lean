import Emit.Fixtures
import Emit.Binding
/-!
What an interface fronts.

A command and an API each front flows, and the binding says the same things of each: the flow, the field plain text
fills, the field of an ending that is given as plain text, the endings that mean failure, and the handoffs that are a
quiet success. Each word is held to the flow here, once, with one refusal for both kinds.
-/
namespace Emit

open Flow
open Lean (Json)

/-- The flows a run of `f` can be in: `f`, and every flow it runs. -/
def covered (flows : List Flow) (f : Flow) : List Flow :=
  let names := closure (flowRefs flows) flows.length [f.name]
  flows.filter (fun g => names.contains g.name)

def kindWord (k : NodeKind) : String :=
  match k with
  | .function => "function"
  | .handoff => "handoff"
  | .flow => "flow"
  | .relation => "relation"
  | .effect => "effect"

def listed (xs : List String) : String := if xs.isEmpty then "none" else ", ".intercalate xs

/-- An operation, checked against the flows. -/
structure Fronted where
  flow : Flow
  start : Node
  operation : Operation
  /-- The quiet handoffs, each as its flow and its node. -/
  quiet : List (String × String)
  /-- Every handoff a run of the flow can rest at, each as its flow and its node. -/
  handoffs : List (String × String)

/-- The operation `o` of the interface `what`, or why it can't be: each word the binding gives is held to the flow. -/
def checkOperation (what : String) (o : Operation) (flows emitted : List Flow) : Except String Fronted := do
  let f ← match emitted.find? (·.name == o.flow.toLower) with
    | some f => pure f
    | none => throw s!"{what}: it fronts the flow {o.flow.toLower}, which the package doesn't hold. It holds {listed (emitted.map (·.name))}"
  let start ← match f.node? f.start with
    | some n => pure n
    | none => throw s!"{what}: the flow {f.name} has no start"
  -- The content field is a field of the input, and is text.
  if let some field := o.content then
    match start.inTy with
    | .record fs =>
      match fs.find? field with
      | none => throw s!"{what}: content is {field}, and the input of {f.name} has no such field. It has {listed fs.names}"
      | some .text => pure ()
      | some _ => throw s!"{what}: content is {field}, which isn't Text in the input of {f.name}. Plain text can fill only a Text field"
    | _ => throw s!"{what}: content is {field}, and the input of {f.name} is no record, so it has no fields. Leave content out: it takes JSON"
  -- The endings: each case that ends a run of the flow, with what it carries.
  let endings := f.nodes.flatMap (fun n => n.ends.map (fun c => (c, (n.out.find? c).getD Ty.unit)))
  let cases := (endings.map (·.1)).eraseDups
  for (c, field) in o.plain do
    if !cases.contains c then
      throw s!"{what}: plain names the case {c}, which ends no run of {f.name}. Its endings are {listed cases}"
    for (_, t) in endings.filter (·.1 == c) do
      match t with
      | .record fs =>
        match fs.find? field with
        | none => throw s!"{what}: plain gives {field} for the ending {c}, which has no such field. It has {listed fs.names}"
        | some .text => pure ()
        | some _ => throw s!"{what}: plain gives {field} for the ending {c}, and that field isn't Text"
      | _ => throw s!"{what}: plain gives {field} for the ending {c}, which carries no record, so it has no fields"
  for c in o.fails do
    if !cases.contains c then
      throw s!"{what}: fails names the case {c}, which ends no run of {f.name}. Its endings are {listed cases}"
  -- The quiet handoffs: each a handoff of the flow, or of a flow it runs.
  let reach := covered flows f
  let handoffs := reach.flatMap (fun g => (g.nodes.filter (·.kind == .handoff)).map (fun n => (g.name, n.name)))
  let shown := fun ((g, n) : String × String) => if g == f.name then n else s!"{g}/{n}"
  let mut quiet : List (String × String) := []
  for q in o.quiet do
    let (g, n) := match q.toLower.splitOn "/" with
      | [g, n] => (g, n)
      | _ => (f.name.toLower, q.toLower)
    match (reach.find? (·.name.toLower == g)).bind (fun flow => (flow.nodes.find? (·.name.toLower == n)).map (fun node => (flow, node))) with
    | none => throw s!"{what}: quiet names {q.toLower}, and a run of {f.name} has no such node. Its handoffs are {listed (handoffs.map shown)}"
    | some (flow, node) =>
      if node.kind != .handoff then
        throw s!"{what}: quiet names {q.toLower}, which is a {kindWord node.kind} node and no handoff. The handoffs of {f.name} are {listed (handoffs.map shown)}"
      quiet := quiet ++ [(flow.name, node.name)]
  pure { flow := f, start, operation := o, quiet, handoffs }

end Emit
