import Lean.Data.Json
import Flow.Parse
import Flow.Provided
import Flow.Json
/-!
A flow as data: nodes, edges, and how they are read from JSON.

The file is `{"flows": [{"name", "start", "types", "nodes": [...], "edges": [...]}]}`. Every text field is parsed
here, so a `Flow` holds types and expressions, never text. Names of flows, nodes and edges are lower-cased, because
Chthonios names ignore case. The names of cases keep their case.
-/
namespace Flow
open Lean (Json)

inductive NodeKind where
  | function | relation | effect | handoff | flow
  deriving DecidableEq, Repr

structure Node where
  name : String
  kind : NodeKind
  inTy : Ty
  /-- The cases of the node's output. A handoff has none. -/
  out : Fields
  /-- The cases that end the run. -/
  ends : List String
  transform : Option Expr
  ensures : Option Expr
  /-- Pairs of an input and the output the node gave for it. -/
  examples : List (Value × Value)
  /-- What is wrong with each example that isn't of the node's types. -/
  badExamples : List String
  /-- The `each` edge whose runs meet at this node. -/
  gathers : Option String
  /-- For a `flow` node, the flow it stands for. -/
  sub : Option String
  /-- `ensures` as it was written, for reports. -/
  ensuresText : String := ""
  deriving Repr

structure Edge where
  name : String
  src : String
  dst : String
  /-- The case of the source node's output that this edge handles. -/
  onCase : String
  guard : Option Expr
  bind : Expr
  /-- A list. The flow `via` is run once for each element, and `dst` gathers what they give. -/
  each : Option Expr
  via : Option String
  /-- The most times one run may take this edge. When they are spent, the run goes to `otherwise`. -/
  bound : Option Nat
  otherwise : Option String
  /-- `guard` as it was written, for reports. -/
  guardText : String := ""
  /-- `bind` and `each` as they were written, for a player. -/
  bindText : String := ""
  eachText : String := ""
  deriving Repr

structure Flow where
  name : String
  start : String
  nodes : List Node
  edges : List Edge
  /-- The provided interfaces the flow may call: the standard set, then its own. -/
  provided : List Provided := []
  /-- The types the flow declares, by name, each with its names replaced. The generator names its output by them. -/
  types : List (String × Ty) := []
  deriving Repr

def Flow.node? (f : Flow) (name : String) : Option Node := f.nodes.find? (fun n => n.name == name)

def findFlow (flows : List Flow) (name : String) : Option Flow := flows.find? (fun f => f.name == name)

def Fields.snoc : Fields → String → Ty → Fields
  | .nil, n, t => .cons n t .nil
  | .cons m u rest, n, t => .cons m u (rest.snoc n t)

/-- A node's cases, with `Wait` added for a gathering node. -/
def Node.outW (n : Node) : Fields := if n.gathers.isSome then n.out.snoc "Wait" Ty.unit else n.out

def optStr (j : Json) (field : String) : Except String (Option String) :=
  match j.getObjVal? field with
  | .error _ => pure none
  | .ok .null => pure none
  | .ok (.str s) => pure (some s)
  | .ok _ => throw s!"field {field}: expected text"

def reqStr (j : Json) (field : String) : Except String String := do
  match ← optStr j field with
  | some s => pure s
  | none => throw s!"field {field}: is missing"

def optArr (j : Json) (field : String) : Except String (List Json) :=
  match j.getObjVal? field with
  | .error _ => pure []
  | .ok .null => pure []
  | .ok (.arr xs) => pure xs.toList
  | .ok _ => throw s!"field {field}: expected a list"

/-- Refuses a field that isn't one of `allowed`, so a misspelt field isn't dropped without a word. -/
def onlyFields (j : Json) (what : String) (allowed : List String) : Except String Unit :=
  match j with
  | .obj kvs =>
    match (kvs.toList.map (·.1)).find? (fun k => !allowed.contains k) with
    | some k => throw s!"field {k}: isn't a field of {what}. The fields are {", ".intercalate allowed}"
    | none => pure ()
  | _ => pure ()

/-- Parses an optional text field, and says which field when it fails. -/
def optParse (j : Json) (field : String) (parse : String → Except String α) : Except String (Option α) := do
  match ← optStr j field with
  | none => pure none
  | some s => (some <$> parse s).mapError (fun e => s!"field {field}: {e}")

def kindOf (s : String) : Except String NodeKind :=
  match s with
  | "function" => pure .function
  | "relation" => pure .relation
  | "effect" => pure .effect
  | "handoff" => pure .handoff
  | "flow" => pure .flow
  | other => throw s!"field kind: {other} isn't function, relation, effect, handoff or flow"

def loadNode (types : TyEnv) (provided : List Provided) (j : Json) : Except String Node := do
  let name := (← reqStr j "name").toLower
  (do
    onlyFields j "a node" ["name", "kind", "in", "out", "ends", "transform", "ensures", "examples", "gathers", "flow"]
    let kind ← kindOf (← reqStr j "kind")
    let inTy ← match ← optParse j "in" (parseTy types) with
      | some t => pure t
      | none => throw "field in: is missing"
    let out ← match ← optParse j "out" (parseTy types) with
      | some (.union cs) => pure cs
      | some _ => throw "field out: expected a union of cases, such as | Done | Failed { reason: Text }"
      | none => pure Fields.nil
    let ends ← (← optArr j "ends").mapM (fun (e : Json) => match e with
      | Json.str s => (pure s : Except String String)
      | _ => throw "field ends: expected a list of case names")
    let transform ← optParse j "transform" (parseExpr · provided)
    let ensures ← optParse j "ensures" (parseExpr · provided)
    let gathers := (← optStr j "gathers").map String.toLower
    let sub := (← optStr j "flow").map String.toLower
    let mut examples : List (Value × Value) := []
    let mut bad : List String := []
    let mut i := 0
    for ex in ← optArr j "examples" do
      let read := do
        onlyFields ex "an example" ["in", "out"]
        let ij ← (ex.getObjVal? "in").mapError (fun _ => "in is missing")
        let oj ← (ex.getObjVal? "out").mapError (fun _ => "out is missing")
        let iv ← (Value.fromJson inTy ij).mapError (fun e => s!"in: {e}")
        let ov ← (Value.fromJson (.union out) oj).mapError (fun e => s!"out: {e}")
        pure (iv, ov)
      match read with
      | .ok pair => examples := examples ++ [pair]
      | .error e => bad := bad ++ [s!"example {i}: {e}"]
      i := i + 1
    pure { name, kind, inTy, out, ends, transform, ensures, examples, badExamples := bad, gathers, sub,
           ensuresText := (← optStr j "ensures").getD "" : Node }
  ).mapError (fun e => s!"node {name}, {e}")

def loadEdge (provided : List Provided) (j : Json) : Except String Edge := do
  let name := (← reqStr j "name").toLower
  (do
    onlyFields j "an edge" ["name", "from", "to", "case", "guard", "bind", "each", "via", "bound", "otherwise"]
    let src := (← reqStr j "from").toLower
    let dst := (← reqStr j "to").toLower
    let onCase ← reqStr j "case"
    let guard ← optParse j "guard" (parseExpr · provided)
    let bind ← match ← optParse j "bind" (parseExpr · provided) with
      | some e => pure e
      | none => throw "field bind: is missing"
    let each ← optParse j "each" (parseExpr · provided)
    let via := (← optStr j "via").map String.toLower
    let bound ← match j.getObjVal? "bound" with
      | .error _ => pure none
      | .ok .null => pure none
      | .ok b => match b.getNat? with
        | .ok n => pure (some n)
        | .error _ => throw "field bound: expected a whole number, zero or more"
    let otherwise := (← optStr j "otherwise").map String.toLower
    pure { name, src, dst, onCase, guard, bind, each, via, bound, otherwise,
           guardText := (← optStr j "guard").getD "",
           bindText := (← optStr j "bind").getD "", eachText := (← optStr j "each").getD "" : Edge }
  ).mapError (fun e => s!"edge {name}, {e}")

def loadFlow (j : Json) : Except String Flow := do
  let name := (← reqStr j "name").toLower
  (do
    onlyFields j "a flow" ["name", "start", "types", "nodes", "edges"]
    let start := (← reqStr j "start").toLower
    let (types, provided) ← match ← optStr j "types" with
      | some src => (parseDecls src standardProvided).mapError (fun e => s!"field types: {e}")
      | none => pure ([], standardProvided)
    let nodes ← (← optArr j "nodes").mapM (loadNode types provided)
    let edges ← (← optArr j "edges").mapM (loadEdge provided)
    pure { name, start, nodes, edges, provided, types : Flow }
  ).mapError (fun e => s!"flow {name}, {e}")

/-- Reads every flow in a file, and parses every text field. -/
def loadFlows (j : Json) : Except String (List Flow) :=
  match j.getObjVal? "flows" with
  | .ok (.arr fs) => do
    onlyFields j "the file" ["flows"]
    fs.toList.mapM loadFlow
  | _ => throw "expected an object with a list called flows"

end Flow
