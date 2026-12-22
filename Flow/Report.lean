import Flow.Exec
/-! What the program prints: a run, and later a check, as JSON and as text. -/
namespace Flow
open Lean (Json)

def nodeOf (flows : List Flow) (flow node : String) : Option Node :=
  (findFlow flows flow).bind (fun f => f.node? node)

def Visit.toJson (flows : List Flow) (v : Visit) : Json :=
  match nodeOf flows v.flow v.node with
  | none => Json.mkObj [("flow", .str v.flow), ("node", .str v.node)]
  | some n =>
    Json.mkObj ([("flow", Json.str v.flow), ("node", .str v.node), ("in", v.input.toJson n.inTy)]
      ++ (match v.output with
          | some o => [("out", o.toJson (.union n.outW))]
          | none => [])
      ++ (match v.edge with
          | some e => [("edge", Json.str e)]
          | none => []))

/-- Where a run rests. Values are printed by the types of the node the run rests at, in the flow `flow`. -/
def Rest.toJson (flows : List Flow) (flow : String) (r : Rest) : Json :=
  let node? := fun name => nodeOf flows flow name
  match r with
  | .ended node tag payload =>
    Json.mkObj ([("ended", Json.str node), ("case", .str tag)]
      ++ (match (node? node).bind (fun n => n.out.find? tag) with
          | some (.record .nil) => []
          | some ct => [("value", payload.toJson ct)]
          | none => []))
  | .handedOff node input =>
    Json.mkObj ([("handedOff", Json.str node)]
      ++ (match node? node with
          | some n => [("input", input.toJson n.inTy)]
          | none => []))
  | .waiting node => Json.mkObj [("waiting", .str node)]
  | .unanswered node input =>
    Json.mkObj ([("unanswered", Json.str node)]
      ++ (match node? node with
          | some n => [("input", input.toJson n.inTy)]
          | none => []))
  | .noEdge node output matching =>
    Json.mkObj ([("noEdge", Json.str node), ("matching", Json.arr (matching.map Json.str).toArray)]
      ++ (match node? node with
          | some n => [("output", output.toJson (.union n.outW))]
          | none => []))
  | .broken node why => Json.mkObj [("broken", .str node), ("why", .str why)]
  | .outOfFuel => Json.mkObj [("outOfFuel", .bool true)]

def Run.toJson (flows : List Flow) (r : Run) : Json :=
  let flow := (r.visits.getLast?.map (·.flow)).getD ""
  Json.mkObj [("visits", Json.arr (r.visits.map (Visit.toJson flows)).toArray), ("rest", r.rest.toJson flows flow)]

end Flow
