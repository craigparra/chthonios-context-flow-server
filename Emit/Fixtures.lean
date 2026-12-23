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

/-- JSON to try each scalar type's reading on: what it reads, what it nearly reads, and what it must refuse. -/
def scalarCandidates (s : Scalar) : List Json :=
  let strs := fun (ts : List String) => ts.map Json.str
  let num := fun (m : Int) (e : Nat) => Json.num ⟨m, e⟩
  match s.range? with
  | some (lo, hi) =>
    [intToJson lo, intToJson hi, intToJson (lo - 1), intToJson (hi + 1), num lo 0, num hi 0, num 15 1, num 0 0,
     .str "1", .str (toString hi), .str "9007199254740993", .str "9007199254740992", .bool true, .null]
  | none =>
    match s with
    | .decimal => strs ["0", "-0", "-0.0", "0.0", "0.00", "00.1", "01", "1.", ".5", "1.50", "-12.50", "+1", "1e2", " 1", "1 ",
        "١", "1,5", "", "-", "99999999999999999999999999.000000000000000000001"] ++ [num 15 1, .null]
    | .float32 | .float64 =>
      [num 0 0, num 15 1, num (-15) 1, num 1 1, num 16777217 0, num 9007199254740993 0, num 1 46, num 1 324, num 25 325,
       num 5 324, num 34028235 0, num ((10 : Int) ^ 38 * 35) 1, num ((10 : Int) ^ 39) 0, num ((10 : Int) ^ 308 * 18) 1,
       num ((10 : Int) ^ 309) 0, num (-(10 : Int) ^ 400) 0, num 340282356779733661637539395458142568447 0,
       num 340282356779733661637539395458142568448 0, num 1401298464324817 60, num 7006492321624085 61,
       num 7006492321624086 61, num 24703282292062327 340, num 24703282292062328 340]
      ++ strs ["NaN", "Infinity", "-Infinity", "-0.0", "nan", "inf", "+Infinity", "1.5", "0.0", "-0"] ++ [.bool false, .null]
    | .bytes => strs ["", "AA==", "AAA=", "AAAA", "AB==", "AAB=", "A", "AA", "AAA", "AA=A", "=AAA", "AA==AA==", "aGk-", "aGk_",
        "aGk/", "aGk+", "aGk=\n", " aGk=", "////", "/w=="] ++ [num 5 0, .null]
    | .uuid => strs ["123e4567-e89b-12d3-a456-426614174000", "123E4567-E89B-12D3-A456-426614174000",
        "123e4567-E89B-12d3-A456-426614174000", "123e4567-e89b-12d3-a456-42661417400", "123e4567-e89b-12d3-a456-4266141740000",
        "{123e4567-e89b-12d3-a456-426614174000}", "123e4567e89b12d3a456426614174000", "123g4567-e89b-12d3-a456-426614174000",
        "123e4567-e89b-12d3-a456_426614174000", "123e4567-e89b-12d3-a456-42661417400K", "", "123e4567-e89b-12d3-a456-426614174000\n"]
        ++ [.null]
    | .uri => strs ["a:", ":a", "1a:b", "a1:b", "a b:c", "http://x y", "a+b-c.d:rest", "a_b:c", "http://example.org/\x7f",
        "http://example.org/\t", "", "é:x", "a:é", "urn:x:1", "a", "A:"] ++ [.null]
    | .date => strs ["2024-02-29", "2023-02-29", "1900-02-29", "2000-02-29", "0000-01-01", "0001-01-01", "9999-12-31",
        "10000-01-01", "2024-2-29", "2024-13-01", "2024-00-10", "2024-01-00", "2024-04-31", "2024-12-31", "2024-01-01T00:00:00Z",
        "20240101", "-001-01-01", "٢٠٢٤-01-01", ""] ++ [num 0 0, .null]
    | .time => strs ["00:00:00", "23:59:59.999999999", "24:00:00", "23:59:60", "12:60:00", "12:00", "12:00:00.",
        "12:00:00.1234567891", "1:00:00", "12:00:00.5", "12:00:00.500", "12:00:00,5", "12:00:00Z", " 12:00:00"] ++ [.null]
    | .instant => strs ["2026-12-23T13:05:00Z", "2026-12-23T13:05:00+01:00", "2026-12-23T13:05:00-23:59",
        "2026-12-23T13:05:00+24:00", "2026-12-23T13:05:00+01:60", "2026-12-23T13:05:00z", "2026-12-23t13:05:00Z",
        "2026-12-23 13:05:00Z", "2026-12-23T13:05:00", "2026-12-23T13:05:00.5+05:30", "2026-12-23T13:05Z",
        "0001-01-01T00:00:00Z", "0001-01-01T00:00:00+00:01", "9999-12-31T23:59:59.999999999Z",
        "9999-12-31T23:59:59.999999999-00:01", "2026-12-23T24:00:00Z", "2026-12-23T13:05:00+0100", "2026-12-23T13:05:00Z ",
        "2026-02-30T00:00:00Z", "T00:00:00Z"] ++ [.null]
    | .duration => strs ["PT0S", "-PT0S", "PT1H", "PT1M", "PT1H2M3.5S", "PT90S", "PT0.000000001S", "-PT0.5S", "P1D", "PT",
        "P", "PT1S1M", "PT1M1H", "PT1.S", "PT.5S", "PT1.0000000001S", "pt1s", "PT1H1H", "+PT1S", "PT-1S", "PT1H30",
        "PT99999999999999999999H", "PT1.5H", "PT 1S", ""] ++ [num 90 0, .null]
    | _ => []

/-- For each scalar type of a package, JSON with what Lean makes of it: the value as Lean writes it again, or that
Lean refuses it. Lean judges the text the file holds, as the Python does. -/
def scalarFixtures (scalars : List Scalar) : Json :=
  let cases := scalars.flatMap (fun s => (scalarCandidates s).eraseDups.mapIdx (fun i j =>
    let asRead := (Json.parse j.compress).toOption.getD j
    let more := match s.fromJson asRead with
      | .ok v => [("refused", Json.bool false), ("value", s.toJson v)]
      | .error _ => [("refused", Json.bool true)]
    Json.mkObj ([("name", .str s!"{s.name}-{i}"), ("type", .str s.name), ("json", asRead)] ++ more)))
  Json.mkObj [("cases", .arr cases.toArray)]

/-- Every array of `j` changed by `f`, the inner ones first. -/
partial def mapArrays (f : Array Json → Array Json) : Json → Json
  | .arr xs => .arr (f (xs.map (mapArrays f)))
  | .obj kvs => Json.mkObj (kvs.toList.map (fun (k, v) => (k, mapArrays f v)))
  | j => j

/-- The array of `j` that is met at `target`, counting from the outside in, changed by `f`. -/
partial def mapArrayAt (target : Nat) (f : Array Json → Array Json) : Json → StateM Nat Json
  | .arr xs => do
    let i ← get
    set (i + 1)
    let inner ← xs.mapM (mapArrayAt target f)
    pure (.arr (if i == target then f inner else inner))
  | .obj kvs => do pure (Json.mkObj (← kvs.toList.mapM (fun (k, v) => do pure (k, ← mapArrayAt target f v))))
  | j => pure j

/-- JSON for a type as a caller might send it and no other fixture holds it: the longest of `values` with every array
turned round, and for each of its first arrays, with the array's first element given twice and with that element's
last field gone. Then with each of its own first fields gone, and `null`. One array is changed at a time, so that
each refusal has one cause. -/
def readCandidates (t : Ty) (values : List Value) : List Json :=
  let longest := (values.map (fun v => v.toJson t)).foldl (fun (best : Option Json) j =>
    match best with
    | some b => if j.compress.length > b.compress.length then some j else some b
    | none => some j) none
  match longest with
  | none => []
  | some j =>
    let dropped := match j with
      | .obj kvs => ((kvs.toList.map (·.1)).take 6).map (fun k => Json.mkObj (kvs.toList.filter (·.1 != k)))
      | _ => []
    let twice := fun (xs : Array Json) => match xs[0]? with
      | some x => xs.push x
      | none => xs
    let short := fun (xs : Array Json) => match xs[0]? with
      | some (Json.obj kvs) => xs.set! 0 (Json.mkObj kvs.toList.dropLast)
      | _ => xs
    let each := (List.range 6).flatMap (fun i => [((mapArrayAt i twice j).run 0).1, ((mapArrayAt i short j).run 0).1])
    let all := [mapArrays Array.reverse j] ++ each ++ dropped ++ [Json.null]
    (all.map (·.compress)).eraseDups.filter (· != j.compress) |>.filterMap (fun text => (Json.parse text).toOption)

/-- For each node of the flows, JSON for its input with what Lean makes of it: the value as Lean writes it again, or
that Lean refuses it. -/
def readFixtures (flows : List Flow) : Json :=
  let cases := flows.flatMap (fun f => f.nodes.flatMap (fun n =>
    (readCandidates n.inTy (n.examples.map (·.1) ++ boundary [] n.inTy)).mapIdx (fun i j =>
      let more := match Value.fromJson n.inTy j with
        | .ok v => [("refused", Json.bool false), ("value", v.toJson n.inTy)]
        | .error _ => [("refused", Json.bool true)]
      Json.mkObj ([("name", .str s!"{f.name}-{n.name}-{i}"), ("flow", .str f.name), ("node", .str n.name), ("json", j)] ++ more))))
  Json.mkObj [("cases", .arr cases.toArray)]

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
