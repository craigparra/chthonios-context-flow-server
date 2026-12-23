import Flow.Command
import Flow.Report
import Flow.Enumerate
import Emit.Boundary
/-!
Fixtures: for each function node, inputs with the output and the edge Lean's evaluator gives, and for each flow,
whole runs with how they rest. They are JSON that says nothing about a language. Every expected value is computed by
`stepNode` or `exec`, the functions `flow step` and `flow run` use.
-/
namespace Emit
open Flow
open Lean (Json)

/-- The most cases for one node, and for one flow's runs. -/
def fixtureCap : Nat := 24

/-- A fixture that couldn't be computed, for the manifest. -/
structure Missing where
  flow : String
  node : String
  what : String
  why : String
  deriving Repr, BEq

def Missing.toJson (m : Missing) : Json :=
  Json.mkObj [("flow", .str m.flow), ("node", .str m.node), ("what", .str m.what), ("why", .str m.why)]

/-- A node's fixtures, whether the cap cut them short, and what is missing. -/
def nodeFixtures (f : Flow) (n : Node) : Json × Bool × List Missing := Id.run do
  let all := ((n.examples.map (fun ex => ("example", ex.1))) ++ (boundary (literalsOf f n) n.inTy).map (fun v => ("boundary", v)))
  let all := all.foldl (fun acc p => if acc.any (·.2 == p.2) then acc else acc ++ [p]) []
  let chosen := all.take fixtureCap
  let mut cases : List Json := []
  let mut missing : List Missing := []
  let mut taken : List String := []
  let mut counts : List (String × Nat) := []
  let case_ := fun (name why : String) (input out : Value) (edge : Option String) =>
    Json.mkObj [("name", .str name), ("why", .str why), ("in", input.toJson n.inTy),
      ("out", out.toJson (.union n.outW)), ("edge", (edge.map Json.str).getD .null)]
  for (why, input) in chosen do
    let i := (counts.lookup why).getD 0
    counts := (why, i + 1) :: counts.filter (·.1 != why)
    match stepNode World.none f n.name input with
    | some (out, edge) =>
      cases := cases ++ [case_ s!"{why}-{i}" why input out edge]
      taken := taken ++ edge.toList
    | none =>
      missing := missing ++ [⟨f.name, n.name, s!"{why}-{i}", s!"the node gives no output for {(input.toJson n.inTy).compress}"⟩]
  -- An input for each edge that none of those took, among the rest and a small search of the type.
  let more := (all.drop fixtureCap).map (·.2) ++ (enumerate n.inTy 3 400).1
  for e in f.edges.filter (·.src == n.name) do
    if taken.contains e.name then continue
    match more.findSome? (fun input =>
        match stepNode World.none f n.name input with
        | some (out, some edge) => if edge == e.name then some (input, out) else none
        | _ => none) with
    | some (input, out) =>
      cases := cases ++ [case_ s!"edge-{e.name}" s!"edge {e.name}" input out (some e.name)]
      taken := taken ++ [e.name]
    | none => missing := missing ++ [⟨f.name, n.name, s!"edge {e.name}", "no input among those tried takes it"⟩]
  let cut := all.length > fixtureCap
  (Json.mkObj [("flow", .str f.name), ("node", .str n.name), ("cut", .bool cut), ("cases", .arr cases.toArray)], cut, missing)

/-- A flow's run fixtures: each boundary input of its start node, with how the run rests. -/
def runFixtures (flows : List Flow) (f : Flow) : Json × Bool × List Missing := Id.run do
  let start := match f.node? f.start with
    | some s => s
    | none => { name := f.start, kind := .handoff, inTy := Ty.unit, out := .nil, ends := [], transform := none,
                ensures := none, examples := [], badExamples := [], gathers := none, sub := none }
  let all := boundary (f.nodes.flatMap (literalsOf f)).eraseDups start.inTy
  let mut cases : List Json := []
  let mut missing : List Missing := []
  let mut i := 0
  for input in all.take fixtureCap do
    let r := exec World.none flows f (fun _ _ _ => none) input (fuel flows f)
    let name := s!"boundary-{i}"
    i := i + 1
    match r.rest with
    | .ended _ _ _ | .handedOff _ _ | .noEdge _ _ _ =>
      let rest := ((Run.toJson flows r).getObjVal? "rest").toOption.getD .null
      cases := cases ++ [Json.mkObj [("name", .str name), ("in", input.toJson start.inTy), ("rest", rest)]]
    | other =>
      missing := missing ++ [⟨f.name, f.start, s!"run {name}", s!"the run rests in a way the package doesn't have: {(other.toJson flows f.name).compress}"⟩]
  let cut := all.length > fixtureCap
  (Json.mkObj [("flow", .str f.name), ("cut", .bool cut), ("cases", .arr cases.toArray)], cut, missing)

end Emit
