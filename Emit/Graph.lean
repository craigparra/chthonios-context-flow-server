import Flow.Structure
import Emit.Boundary
/-! What a generator asks of a graph, whatever its language: what a flow's run needs, and the expressions at a node. -/
namespace Emit
open Flow

/-- Whether any of the expressions calls a provided interface. -/
def callsAny (es : List Expr) : Bool := es.any (fun e => !e.calls.isEmpty)

/-- What a flow's run carries from node to node. -/
structure FlowNeeds where
  /-- It has an edge with a bound. -/
  budget : Bool := false
  /-- It, or a flow it runs, has an effect or relation node. -/
  supplied : Bool := false
  /-- It, or a flow it runs, calls a provided interface. -/
  provided : Bool := false

def FlowNeeds.any (n : FlowNeeds) : Bool := n.budget || n.supplied || n.provided


/-- The provided interfaces the flow's emitted code calls. -/
def flowCalls (f : Flow) : List String :=
  f.nodes.flatMap (fun n => ((n.transform.map Expr.calls).getD [])
    ++ (if isSupplied n then (n.ensures.map Expr.calls).getD [] else []))
  ++ f.edges.flatMap (fun e => ((e.guard.map Expr.calls).getD []) ++ e.bind.calls ++ ((e.each.map Expr.calls).getD []))

def flowNeeds (flows : List Flow) (f : Flow) : FlowNeeds :=
  let names := closure (flowRefs flows) flows.length [f.name]
  let all := flows.filter (fun g => names.contains g.name)
  { budget := f.edges.any (·.bound.isSome),
    supplied := all.any (fun g => g.nodes.any isSupplied),
    provided := all.any (fun g => !(flowCalls g).isEmpty) }

/-- The edges that leave `n` on the case `c`, in the flow's order. -/
def edgesOn (f : Flow) (n : Node) (c : String) : List Edge := f.edges.filter (fun e => e.src == n.name && e.onCase == c)

/-- The guards of the edges that leave `n`. -/
def guardsOf (f : Flow) (n : Node) : List Expr := (f.edges.filter (·.src == n.name)).filterMap (·.guard)

/-- Every expression a run evaluates at a node: the node's own, and those of the edges that leave it. -/
def nodeExprs (f : Flow) (n : Node) : List Expr :=
  (if n.kind == .function then n.transform.toList else if n.kind == .effect || n.kind == .relation then n.ensures.toList else [])
  ++ (f.edges.filter (·.src == n.name)).flatMap (fun e => e.guard.toList ++ [e.bind] ++ e.each.toList)

/-- The flow and every flow it runs, in the file's order. -/
def flowsFor (flows : List Flow) (f : Flow) : List Flow :=
  let names := closure (flowRefs flows) flows.length [f.name]
  flows.filter (fun g => names.contains g.name)

end Emit
