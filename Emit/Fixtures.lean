import Flow.Command
import Flow.Report
import Flow.Enumerate
import Emit.Boundary
import Emit.Answers
/-!
Fixtures: for each function node, inputs with the output and the edge Lean's evaluator gives, and for each flow,
whole runs with how they rest. They are JSON that says nothing about a language. Every expected value is computed by
`stepNode` or `exec`, the functions `flow step` and `flow run` use.
-/
namespace Emit
open Flow
open Lean (Json)

/-- The most cases for one node, and for one flow's runs. -/
def fixtureCap : Nat := 24  -- a flow's runs may be twice as many

/-- A fixture that couldn't be computed, for the manifest. -/
structure Missing where
  flow : String
  node : String
  what : String
  why : String
  deriving Repr, BEq

def Missing.toJson (m : Missing) : Json :=
  Json.mkObj [("flow", .str m.flow), ("node", .str m.node), ("what", .str m.what), ("why", .str m.why)]

/-- Where an edge leads from an output: the node, and the input the edge's bind gives it. -/
def nextOf (f : Flow) (input out : Value) (edge : Option String) : Json :=
  match out, edge.bind (fun name => f.edges.find? (·.name == name)) with
  | .tag _ payload, some e =>
    match e.each, f.node? e.dst, eval World.none [("out", payload), ("in", input)] e.bind with
    | none, some dst, some w => Json.mkObj [("node", .str dst.name), ("input", w.toJson dst.inTy)]
    | _, _, _ => .null
  | _, _ => .null

/-- A node's fixtures: the JSON, the inputs it holds, whether the cap cut them short, and what is missing. -/
structure NodeFixtures where
  json : Json
  inputs : List Value
  cut : Bool
  missing : List Missing

def nodeFixtures (f : Flow) (n : Node) : NodeFixtures := Id.run do
  let all := ((n.examples.map (fun ex => ("example", ex.1))) ++ (boundary (literalsOf f n) n.inTy).map (fun v => ("boundary", v)))
  let all := all.foldl (fun acc p => if acc.any (·.2 == p.2) then acc else acc ++ [p]) []
  let chosen := all.take fixtureCap
  let mut cases : List Json := []
  let mut inputs : List Value := []
  let mut missing : List Missing := []
  let mut taken : List String := []
  let mut given : List String := []
  let mut counts : List (String × Nat) := []
  let case_ := fun (name why : String) (input out : Value) (edge : Option String) =>
    Json.mkObj [("name", .str name), ("why", .str why), ("in", input.toJson n.inTy),
      ("out", out.toJson (.union n.outW)), ("edge", (edge.map Json.str).getD .null), ("next", nextOf f input out edge)]
  let tagOf := fun (v : Value) => match v with
    | .tag t _ => [t]
    | _ => []
  for (why, input) in chosen do
    let i := (counts.lookup why).getD 0
    counts := (why, i + 1) :: counts.filter (·.1 != why)
    match stepNode World.none f n.name input with
    | some (out, edge) =>
      cases := cases ++ [case_ s!"{why}-{i}" why input out edge]
      inputs := inputs ++ [input]
      taken := taken ++ edge.toList
      given := given ++ tagOf out
    | none =>
      missing := missing ++ [⟨f.name, n.name, s!"{why}-{i}", s!"the node gives no output for {(input.toJson n.inTy).compress}"⟩]
  -- An input for each edge and each case that none of those reached, among the rest and a small search of the type.
  let more := (all.drop fixtureCap).map (·.2) ++ (enumerate n.inTy 3 400).1
  for e in f.edges.filter (·.src == n.name) do
    if taken.contains e.name then continue
    match more.findSome? (fun input =>
        match stepNode World.none f n.name input with
        | some (out, some edge) => if edge == e.name then some (input, out) else none
        | _ => none) with
    | some (input, out) =>
      cases := cases ++ [case_ s!"edge-{e.name}" s!"edge {e.name}" input out (some e.name)]
      inputs := inputs ++ [input]
      taken := taken ++ [e.name]
      given := given ++ tagOf out
    | none => missing := missing ++ [⟨f.name, n.name, s!"edge {e.name}", "no input among those tried takes it"⟩]
  for c in n.out.names do
    if given.contains c then continue
    match more.findSome? (fun input =>
        match stepNode World.none f n.name input with
        | some (out, edge) => if tagOf out == [c] then some (input, out, edge) else none
        | none => none) with
    | some (input, out, edge) =>
      cases := cases ++ [case_ s!"case-{c}" s!"case {c}" input out edge]
      inputs := inputs ++ [input]
      given := given ++ [c]
    | none => missing := missing ++ [⟨f.name, n.name, s!"case {c}", "no input among those tried gives it"⟩]
  let cut := all.length > fixtureCap
  { json := Json.mkObj [("flow", .str f.name), ("node", .str n.name), ("cut", .bool cut), ("cases", .arr cases.toArray)],
    inputs, cut, missing }

/-- The fixtures of an effect or relation node: pairs of an input and an output, each with whether the output keeps
the node's `ensures`, and for one that does, the edge it takes and what the edge's bind gives. -/
def suppliedFixtures (f : Flow) (n : Node) : NodeFixtures := Id.run do
  let ins := ((n.examples.map (·.1)) ++ boundary (literalsOf f n) n.inTy).eraseDups
  let outs := ((n.examples.map (·.2)) ++ boundary [] (.union n.outW)).eraseDups
  let paired := (List.range (max ins.length outs.length)).filterMap (fun k =>
    match ins[k % ins.length]?, outs[k % outs.length]? with
    | some i, some o => some ("boundary", i, o)
    | _, _ => none)
  let all := ((n.examples.map (fun ex => ("example", ex.1, ex.2))) ++ paired).foldl
    (fun acc p => if acc.any (fun q => q.2 == p.2) then acc else acc ++ [p]) []
  let mut cases : List Json := []
  let mut inputs : List Value := []
  let mut missing : List Missing := []
  let mut taken : List String := []
  let mut broke := false
  let mut counts : List (String × Nat) := []
  let case_ := fun (name why : String) (input out : Value) =>
    let (holds, edge) := judged World.none f n input out
    let edge := if holds then edge else none
    Json.mkObj [("name", .str name), ("why", .str why), ("in", input.toJson n.inTy), ("out", out.toJson (.union n.outW)),
      ("holds", .bool holds), ("edge", (edge.map Json.str).getD .null),
      ("next", if holds then nextOf f input out edge else .null)]
  for (why, input, out) in all.take fixtureCap do
    let i := (counts.lookup why).getD 0
    counts := (why, i + 1) :: counts.filter (·.1 != why)
    let (holds, edge) := judged World.none f n input out
    cases := cases ++ [case_ s!"{why}-{i}" why input out]
    inputs := inputs ++ [input]
    if holds then taken := taken ++ edge.toList else broke := true
  let more := ins.flatMap (fun i => outs.map (fun o => (i, o)))
  for e in f.edges.filter (·.src == n.name) do
    if taken.contains e.name then continue
    match more.find? (fun (i, o) => judged World.none f n i o == (true, some e.name)) with
    | some (i, o) =>
      cases := cases ++ [case_ s!"edge-{e.name}" s!"edge {e.name}" i o]
      inputs := inputs ++ [i]
      taken := taken ++ [e.name]
    | none => missing := missing ++ [⟨f.name, n.name, s!"edge {e.name}", "no input and output among those tried take it"⟩]
  if n.ensures.isSome && !broke then
    match more.find? (fun (i, o) => !(judged World.none f n i o).1) with
    | some (i, o) => cases := cases ++ [case_ "breaks-0" "breaks" i o]
    | none => missing := missing ++ [⟨f.name, n.name, "breaks", "no input and output among those tried break its ensures"⟩]
  let cut := all.length > fixtureCap
  { json := Json.mkObj [("flow", .str f.name), ("node", .str n.name),
      ("kind", .str (if n.kind == .relation then "relation" else "effect")), ("cut", .bool cut), ("cases", .arr cases.toArray)],
    inputs := inputs.eraseDups, cut, missing }

/-- A flow's run fixtures: each start input with how the run rests when a node's examples are its only answers, and
then, for each case of each effect or relation node, a run in which the node gives that case. Each carries the
answers it used. -/
def runFixtures (flows : List Flow) (f : Flow) : Json × Bool × List Missing := Id.run do
  let start := match f.node? f.start with
    | some s => s
    | none => { name := f.start, kind := .handoff, inTy := Ty.unit, out := .nil, ends := [], transform := none,
                ensures := none, examples := [], badExamples := [], gathers := none, sub := none }
  -- The boundary inputs, then the inputs the start node's own fixtures found, which reach its edges and cases.
  let found := if start.kind == .function then (nodeFixtures f start).inputs
    else if isSupplied start then start.examples.map (·.1) else []
  let all := ((if isSupplied start then found else [])
    ++ boundary (f.nodes.flatMap (literalsOf f)).eraseDups start.inTy ++ found).eraseDups
  let ps := policies flows f
  let supplied := !(suppliedNodes flows f).isEmpty
  let mut cases : List Json := []
  let mut missing : List Missing := []
  let case_ := fun (name : String) (input : Value) (r : Run) =>
    let rest := ((Run.toJson flows r).getObjVal? "rest").toOption.getD .null
    Json.mkObj ([("name", .str name), ("in", input.toJson start.inTy)]
      ++ (if supplied then [("answers", answersUsed flows r.visits)] else []) ++ [("rest", rest)])
  let rests := fun (r : Run) => match r.rest with
    | .ended _ _ _ | .handedOff _ _ | .noEdge _ _ _ | .waiting _ | .unanswered _ _ => true
    | _ => false
  let mut done : List (Value × Run) := []
  let mut i := 0
  for input in all.take (2 * fixtureCap) do
    let r := exec World.none flows f ((ps.headD { name := "", answers := fun _ _ _ => none }).answers) input (fuel flows f)
    let name := s!"boundary-{i}"
    i := i + 1
    if rests r then
      cases := cases ++ [case_ name input r]
      done := done ++ [(input, r)]
    else
      missing := missing ++ [⟨f.name, f.start, s!"run {name}", s!"the run rests in a way the package doesn't have: {(r.rest.toJson flows f.name).compress}"⟩]
  for p in (ps.drop 1).take (2 * fixtureCap) do
    let (flow, node, c) := p.wants.getD ("", "", "")
    let reaches := fun (r : Run) => rests r && r.visits.any (fun v => v.flow == flow && v.node == node
      && (if c == "" then v.output.isNone else (v.output.map caseOf) == some c))
    match all.findSome? (fun input =>
        let r := exec World.none flows f p.answers input (fuel flows f)
        if reaches r then some (input, r) else none) with
    | some (input, r) =>
      cases := cases ++ [case_ p.name input r]
      done := done ++ [(input, r)]
    | none => missing := missing ++ [⟨flow, node, s!"run {p.name} of {f.name}", s!"no start input among those tried reaches {node} when it gives {if c == "" then "no answer" else c}"⟩]
  -- What no run above may have done: spent a bound, run an each over something, waited at a gathering node.
  let own := fun (v : Visit) => v.flow == f.name
  let goals : List (String × String × String × (Run → Bool)) :=
    f.edges.flatMap (fun e =>
      (match e.bound with
        | some b => [(s!"spends-{e.name}", e.src, s!"spends the bound of {e.name}",
            fun (r : Run) => decide ((r.visits.filter (fun v => own v && v.edge == some e.name)).length > b))]
        | none => [])
      ++ (match e.each with
        | some ex => [(s!"each-{e.name}", e.src, s!"takes {e.name} with something to run",
            fun (r : Run) => r.visits.any (fun v => own v && v.edge == some e.name && (match v.output with
              | some (.tag _ payload) =>
                (match eval World.none [("out", payload), ("in", v.input)] ex with
                  | some (.list (.cons _ _)) => true
                  | _ => false)
              | _ => false)))]
        | none => []))
    ++ (f.nodes.filter (·.gathers.isSome)).map (fun n =>
      (s!"waits-{n.name}", n.name, s!"waits at {n.name}", fun (r : Run) => r.rest == .waiting n.name))
  -- A bound is spent by a number just past it, where the flow counts down.
  let past := (f.edges.filterMap (·.bound)).eraseDups.map (fun (b : Nat) => Int.ofNat b + 1)
  let pool := (all ++ boundary [] start.inTy past ++ (enumerate start.inTy 3 60).1).eraseDups
  let ways : List Answers := [(ps.headD { name := "", answers := fun _ _ _ => none }).answers, generalAnswers flows]
    ++ (ps.filter (fun p => (p.wants.map (·.2.2)) == some "")).map (·.answers)
  for (name, node, what, met) in goals do
    if done.any (fun (_, r) => met r) then continue
    match ways.findSome? (fun answers => pool.findSome? (fun input =>
        let r := exec World.none flows f answers input (fuel flows f)
        if rests r && met r then some (input, r) else none)) with
    | some (input, r) =>
      cases := cases ++ [case_ name input r]
      done := done ++ [(input, r)]
    | none => missing := missing ++ [⟨f.name, node, s!"run {name}", s!"no start input among those tried {what}"⟩]
  -- A run in which a node's answer breaks its `ensures`. Lean refuses such an answer, and the package must stop.
  for (g, n) in suppliedNodes flows f do
    if n.ensures.isNone then continue
    let name := s!"broken-{n.name}"
    if cases.any (fun c => (c.getObjValAs? String "name").toOption == some name) then continue
    let found := done.findSome? (fun (input, r) =>
      (r.visits.find? (fun v => v.flow == g.name && v.node == n.name && v.output.isSome)).bind (fun v =>
        ((boundary [] (.union n.outW)).find? (fun o => !ensuresHolds World.none n v.input o)).map (fun o => (input, r, v, o))))
    match found with
    | some (input, r, v, o) =>
      let before := r.visits.takeWhile (fun w => !(w.flow == v.flow && w.node == v.node && w.input == v.input))
      let answers := answersUsed flows (before ++ [{ v with output := some o }])
      cases := cases ++ [Json.mkObj [("name", .str name), ("in", input.toJson start.inTy), ("answers", answers),
        ("broken", Json.mkObj [("flow", .str g.name), ("node", .str n.name)]), ("rest", .null)]]
    | none => missing := missing ++ [⟨g.name, n.name, s!"run {name} of {f.name}", "no run among those tried reaches it with an output that breaks its ensures"⟩]
  let cut := all.length > 2 * fixtureCap || ps.length > 2 * fixtureCap + 1
  (Json.mkObj [("flow", .str f.name), ("cut", .bool cut), ("cases", .arr cases.toArray)], cut, missing)

end Emit
