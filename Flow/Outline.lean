import Flow.Command
import Flow.Schema
/-! A flow as a player draws it: its nodes and edges, and the schema of each form. -/
namespace Flow
open Lean (Json)

/-- A field when there is something to say, and none otherwise. -/
def said (name : String) (j : Option Json) : List (String × Json) := (j.map (fun j => (name, j))).toList

/-- A text field, left out when it is empty. -/
def saidText (name text : String) : List (String × Json) := if text.isEmpty then [] else [(name, .str text)]

def Node.outline (n : Node) : Json :=
  let handoff := n.kind == .handoff
  let kind := match n.kind with
    | .function => "function" | .relation => "relation" | .effect => "effect" | .handoff => "handoff" | .flow => "flow"
  Json.mkObj ([("name", Json.str n.name), ("kind", .str kind), ("in", tySchema inPlace n.inTy),
      ("examples", .arr (n.examples.map (fun (i, o) => Json.mkObj [("in", i.toJson n.inTy), ("out", o.toJson (.union n.out))])).toArray)]
    ++ (if handoff then [] else [("out", tySchema inPlace (.union n.outW))])
    ++ (if n.ends.isEmpty then [] else [("ends", .arr (n.ends.map Json.str).toArray)])
    ++ said "gathers" (n.gathers.map Json.str) ++ said "runs" (n.sub.map Json.str) ++ saidText "ensures" n.ensuresText)

def Edge.outline (e : Edge) : Json :=
  Json.mkObj ([("name", Json.str e.name), ("from", .str e.src), ("case", .str e.onCase), ("to", .str e.dst)]
    ++ said "bound" (e.bound.map (fun n => Json.num n)) ++ said "otherwise" (e.otherwise.map Json.str) ++ said "via" (e.via.map Json.str)
    ++ saidText "guard" e.guardText ++ saidText "bind" e.bindText ++ saidText "each" e.eachText)

def Provided.outline (d : Provided) : Json :=
  Json.mkObj ([("name", Json.str d.name), ("in", tySchema inPlace (.record d.params)), ("out", tySchema inPlace d.res)]
    ++ saidText "ensures" d.ensuresText)

def Flow.outline (f : Flow) : Json :=
  Json.mkObj [("name", .str f.name), ("start", .str f.start), ("nodes", .arr (f.nodes.map Node.outline).toArray),
    ("edges", .arr (f.edges.map Edge.outline).toArray), ("provided", .arr (f.provided.map Provided.outline).toArray)]

/-- The flow called `flowName` and each it runs. `graph` is the digest of the file they were read from. -/
def outlineRequest (flows : List Flow) (graph flowName : String) : Except String Json := do
  noFaults flows
  let f ← flowCalled flows flowName
  pure (Json.mkObj [("graph", .str graph), ("flow", .str f.name), ("flows", .arr ((flowsFor flows f).map Flow.outline).toArray)])

end Flow
