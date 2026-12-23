import Flow.Command
import Emit.Boundary
import Emit.Run
/-!
Answers for what a flow doesn't compute: what an effect or relation node gives.

A fixture is computed by Lean, so Lean needs an answer wherever a run asks for one. A **policy** gives them, in a
fixed way: a node's own example for that input, else an output at the edges of its type that keeps its `ensures`.
One policy prefers each case of each such node, so that every edge after one is reached by some run. Any answer
that keeps `ensures` is one the flow's proofs cover.
-/
namespace Emit
open Flow
open Lean (Json)

/-- Whether an output keeps the node's `ensures` for an input, and the one edge it takes. -/
def judged (wd : World) (f : Flow) (n : Node) (input out : Value) : Bool × Option String :=
  let edge := match out with
    | .tag tag payload =>
      if (n.gathers.isSome && tag == "Wait") || n.ends.contains tag then none
      else
        match pick wd [("out", payload), ("in", input)] (f.edges.filter (fun e => e.src == n.name && e.onCase == tag)) with
        | .one e => some e.name
        | _ => none
    | _ => none
  (ensuresHolds wd n input out, edge)

/-- The outputs at the edges of the node's type that keep its `ensures` for an input. -/
def keeping (n : Node) (input : Value) : List Value :=
  (boundary [] (.union n.outW)).filter (ensuresHolds World.none n input)

/-- The node's example for an input, when it keeps `ensures`. -/
def exampleFor (n : Node) (input : Value) : Option Value :=
  (n.examples.find? (fun ex => ex.1 == input && ensuresHolds World.none n ex.1 ex.2)).map (·.2)

def caseOf : Value → String
  | .tag t _ => t
  | _ => ""

structure Policy where
  name : String
  answers : Answers
  /-- The flow, node and case it prefers. -/
  wants : Option (String × String × String) := none

/-- The effect and relation nodes of `f` and of every flow it runs. -/
def suppliedNodes (flows : List Flow) (f : Flow) : List (Flow × Node) :=
  let names := closure (flowRefs flows) flows.length [f.name]
  (flows.filter (fun g => names.contains g.name)).flatMap (fun g => (g.nodes.filter isSupplied).map (fun n => (g, n)))

/-- `examples` answers as `flow run` does with no answers given: a node's example, or nothing. Then a policy for
each case of each node, which prefers that case and answers every node, and one for each node, in which that node
alone gives no answer. `wants` names the case, or is empty for no answer. -/
def policies (flows : List Flow) (f : Flow) : List Policy :=
  let nodeOf := fun (flow node : String) => (findFlow flows flow).bind (·.node? node)
  let first : Policy := { name := "examples", answers := fun flow node input => (nodeOf flow node).bind (exampleFor · input) }
  let prefer := (suppliedNodes flows f).flatMap (fun (g, n) => n.out.names.map (fun c => (g, n, c)))
  let names := distinct (prefer.map (fun (_, n, c) => s!"prefer-{n.name}-{c}")) ["examples"]
  let general := fun (flow node : String) (input : Value) =>
    (nodeOf flow node).bind (fun m => (exampleFor m input).orElse (fun _ => (keeping m input).head?))
  let quiet := suppliedNodes flows f
  let silent := (distinct (quiet.map (fun (_, n) => s!"silent-{n.name}")) ("examples" :: names)).zip quiet |>.map
    (fun (name, g, n) =>
      { name, wants := some (g.name, n.name, ""),
        answers := fun flow node input => if flow == g.name && node == n.name then none else general flow node input })
  first :: ((names.zip prefer).map (fun (name, g, n, c) =>
    { name, wants := some (g.name, n.name, c),
      answers := fun flow node input =>
        (nodeOf flow node).bind (fun m =>
          let ex := exampleFor m input
          let ks := keeping m input
          if flow == g.name && node == n.name then
            (ex.filter (caseOf · == c)).orElse (fun _ => (ks.find? (caseOf · == c)).orElse (fun _ => ex.orElse (fun _ => ks.head?)))
          else ex.orElse (fun _ => ks.head?)) }) ++ silent)

/-- An answer for every effect and relation node: its example for the input, else the first output at the edges of
its type that keeps its `ensures`. -/
def generalAnswers (flows : List Flow) : Answers := fun flow node input =>
  ((findFlow flows flow).bind (·.node? node)).bind (fun m => (exampleFor m input).orElse (fun _ => (keeping m input).head?))

/-- The answers a run used: each flow's name, to each node's name, to its pairs of `in` and `out`. They are kept by
flow because two flows may each have a node of one name. `flow run --answers` reads the inner objects. -/
def answersUsed (flows : List Flow) (visits : List Visit) : Json :=
  let pairs := visits.filterMap (fun v =>
    match (findFlow flows v.flow).bind (·.node? v.node), v.output with
    | some n, some o =>
      if isSupplied n then some ((v.flow, n.name), Json.mkObj [("in", v.input.toJson n.inTy), ("out", o.toJson (.union n.outW))]) else none
    | _, _ => none)
  let keys := (pairs.map (·.1)).eraseDups
  let flowNames := (keys.map (·.1)).eraseDups
  Json.mkObj (flowNames.map (fun flow => (flow, Json.mkObj ((keys.filter (·.1 == flow)).map (fun key =>
    (key.2, Json.arr ((pairs.filter (·.1 == key)).map (·.2)).eraseDups.toArray))))))

end Emit
