import Flow.Exec
import Flow.Obligations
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

def Rest.node : Rest → Option String
  | .ended n _ _ | .handedOff n _ | .waiting n | .unanswered n _ | .noEdge n _ _ | .broken n _ => some n
  | .outOfFuel => none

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
  let top := (r.visits.head?.map (·.flow)).getD ""
  -- An ending is always the top flow's. Any other rest is at the last visit of the node it names.
  let flow := match r.rest with
    | .ended _ _ _ => top
    | rest =>
      match rest.node.bind (fun name => r.visits.reverse.find? (·.node == name)) with
      | some v => v.flow
      | none => top
  Json.mkObj [("visits", Json.arr (r.visits.map (Visit.toJson flows)).toArray), ("rest", r.rest.toJson flows flow)]

def Obligation.toJson (o : Obligation) : Json :=
  Json.mkObj ([("id", Json.str o.id), ("subject", .str o.subject), ("kind", .str o.kind), ("statement", .str o.statement)]
    ++ (match o.status with
        | .proved => [("status", Json.str "proved")]
        | .refuted c => [("status", .str "refuted"), ("counterexample", c)]
        | .unsettled n cut => [("status", .str "open"), ("searched", Json.num n), ("cutShort", .bool cut)]))

def Check.toJson (c : Check) : Json :=
  Json.mkObj [
    ("flow", .str c.flow), ("status", .str c.status),
    ("faults", Json.arr (c.faults.map (fun x => Json.mkObj [("subject", .str x.subject), ("message", .str x.message)])).toArray),
    ("obligations", Json.arr (c.obligations.map Obligation.toJson).toArray),
    ("unreached", Json.arr (c.unreached.map Json.str).toArray)]

def Obligation.toText (o : Obligation) : String :=
  let head := s!"{o.kind} {o.subject}: {o.statement}"
  match o.status with
  | .proved => s!"  proved   {head}\n           every value was tried"
  | .refuted c => s!"  refuted  {head}\n           counterexample: {c.compress}"
  | .unsettled n cut =>
    s!"  open     {head}\n           {n} tried, none failed" ++ (if cut then "; the search was cut short" else "")

def Check.toText (c : Check) : String :=
  "\n".intercalate (
    [s!"flow {c.flow}: {c.status}"]
    ++ c.faults.map (fun x => s!"  fault    {x.subject}: {x.message}")
    ++ c.obligations.map Obligation.toText
    ++ c.unreached.map (fun n => s!"  note     the node {n} can't be reached from the start"))

end Flow
