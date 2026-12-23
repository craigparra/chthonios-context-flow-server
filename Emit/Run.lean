import Emit.Expr
/-!
A flow as a Python module: a function for each function node, and `run`, which follows the graph as `exec` does.

For each node, `_<node>_edges` gives the edges whose guards hold for an output, and `_at_<node>` runs the node and
goes where the one edge leads. A run rests where a case ends it, at a handoff, or where no one edge holds.
-/
namespace Emit
open Flow

/-- The module a flow is written to. -/
def flowModuleName (f : Flow) : String :=
  let s := snake f.name
  if ["types", "codec", "json", "sys", "re", "unittest", "pathlib"].contains s || pyKeywords.contains s then s ++ "_flow" else s

def edgesFn (n : Node) : String := s!"_edges_of_{nodeFn n}"
def bindFn (e : Edge) : String := s!"_bind_{snake e.name}"
/-- The name a module knows another flow's module by. -/
def subModule (g : Flow) : String := s!"_{flowModuleName g}"
def atFn (n : Node) : String := s!"_at_{nodeFn n}"

def refuseNode (f : Flow) (n : Node) (what : String) : M α :=
  throw s!"flow emit can't yet emit {what}: flow {f.name}, node {n.name}"

def refuseEdge (f : Flow) (e : Edge) (what : String) : M α :=
  throw s!"flow emit can't yet emit {what}: flow {f.name}, edge {e.name}"

/-- The edges that leave `n` on the case `c`, in the flow's order. -/
def edgesOn (f : Flow) (n : Node) (c : String) : List Edge := f.edges.filter (fun e => e.src == n.name && e.onCase == c)

/-- `_<node>_edges`: the names of the edges whose guards hold. -/
def edgesFunction (f : Flow) (n : Node) (inT outT : String) : M (List String × List String) := do
  let mut arms : List String := []
  let mut needs : List String := []
  for (c, ct) in n.out.toList do
    let es := edgesOn f n c
    if es.isEmpty then continue
    let cls ← caseClass c ct
    let binds := ct != Ty.unit && es.any (·.guard.isSome)
    let mut body : List String := []
    for e in es do
      match e.guard with
      | none => body := body ++ [s!"edges.append({pyString e.name})"]
      | some g =>
        let names := (if ct == Ty.unit then [] else [("out", "out")]) ++ [("in", "input")]
        let (cg, sc) ← located s!"flow {f.name}, edge {e.name}"
          ((compile (edgeCtx n ct) .bool g).run (Scope.start (← get) f n names))
        needs := needs ++ sc.needs
        body := body ++ cg.stmts ++ [s!"if {cg.expr}:"] ++ indent [s!"edges.append({pyString e.name})"]
    arms := arms ++ [s!"case {cls}({if binds then "out" else ""}):"] ++ indent body
  let head := s!"def {edgesFn n}(input: {inT}, output: {outT}) -> list[str]:"
  if arms.isEmpty then pure ([head] ++ indent ["return []"], needs)
  else pure ([head] ++ indent (["edges = []", "match output:"] ++ indent arms ++ ["return edges"]), needs)

/-- What `_at_<node>` does once it has `output`: end, follow the one edge, or rest for want of one. -/
def afterOutput (f : Flow) (n : Node) : M (List String × List String) := do
  let flowName := pyString f.name
  let nodeName := pyString n.name
  let cases := n.out.toList
  let ended (c : String) (ct : Ty) : String :=
    s!"return Ended({flowName}, {nodeName}, {pyString c}, {if ct == Ty.unit then "None" else "output.value"})"
  if cases.all (fun (c, _) => n.ends.contains c) then
    let mut lines : List String := []
    for (c, ct) in cases.dropLast do
      lines := lines ++ [s!"if isinstance(output, {← caseClass c ct}):"] ++ indent [ended c ct]
    match cases.getLast? with
    | some (c, ct) => pure (lines ++ [ended c ct], [])
    | none => refuseNode f n "a node with no cases"
  else
    let mut lines : List String := []
    let needs : List String := []
    for (c, ct) in cases do
      if n.ends.contains c then
        lines := lines ++ [s!"if isinstance(output, {← caseClass c ct}):"] ++ indent [ended c ct]
    lines := lines ++ [s!"edges = {edgesFn n}(input, output)"]
    for (c, _) in cases do
      for e in edgesOn f n c do
        if e.each.isSome || e.via.isSome then refuseEdge f e "an each edge"
        if e.bound.isSome || e.otherwise.isSome then refuseEdge f e "an edge with a bound"
        let dst ← match f.node? e.dst with
          | some d => pure d
          | none => throw s!"flow {f.name}, edge {e.name}: no node {e.dst}"
        let bound := s!"{bindFn e}(input, output)"
        let goes := if dst.kind == .handoff then s!"return HandedOff({flowName}, {pyString dst.name}, {bound})"
          else s!"return {atFn dst}({bound})"
        lines := lines ++ [s!"if edges == [{pyString e.name}]:"] ++ indent [goes]
    pure (lines ++ [s!"return NoEdge({flowName}, {nodeName}, output, edges)"], needs)

/-- `_bind_<edge>` for each edge that leaves `n`: the input of the node the edge leads to. -/
def bindFunctions (f : Flow) (n : Node) (inT outT : String) : M (List (List String) × List String) := do
  let mut blocks : List (List String) := []
  let mut needs : List String := []
  for (c, ct) in n.out.toList do
    for e in edgesOn f n c do
      if e.each.isSome || e.via.isSome then refuseEdge f e "an each edge"
      if e.bound.isSome || e.otherwise.isSome then refuseEdge f e "an edge with a bound"
      let dst ← match f.node? e.dst with
        | some d => pure d
        | none => throw s!"flow {f.name}, edge {e.name}: no node {e.dst}"
      let names := (if ct == Ty.unit then [] else [("out", "out")]) ++ [("in", "input")]
      let (cb, sc) ← located s!"flow {f.name}, edge {e.name}"
        ((compile (edgeCtx n ct) dst.inTy e.bind).run (Scope.start (← get) f n names))
      needs := needs ++ sc.needs
      let out := if sc.refs.contains "out" then ["out = output.value"] else []
      let dstT ← tyName (inputHint dst) dst.inTy
      blocks := blocks ++ [[s!"def {bindFn e}(input: {inT}, output: {outT}) -> {dstT}:"]
        ++ indent (out ++ cb.stmts ++ [s!"return {cb.expr}"])]
  pure (blocks, needs)

/-- Everything a module holds for one node. -/
def nodeBlocks (flows : List Flow) (f : Flow) (n : Node) : M (List (List String) × List String) := do
  if n.gathers.isSome then refuseNode f n "a node that gathers"
  match n.kind with
  | .handoff => pure ([], [])
  | .effect => refuseNode f n "an effect node"
  | .relation => refuseNode f n "a relation node"
  | .function | .flow => do
    let inT ← tyName (inputHint n) n.inTy
    let outT ← tyName (outputHint n) (.union n.out)
    let (edges, needs1) ← edgesFunction f n inT outT
    let (after, needs2) ← afterOutput f n
    let (binds, needs3) ← bindFunctions f n inT outT
    if n.kind == .function then
      let (fn, needs0) ← nodeFunction f n
      let at_ := [s!"def {atFn n}(input: {inT}) -> Rest:"] ++ indent ([s!"output = {nodeFn n}(input)"] ++ after)
      pure ([fn, edges] ++ binds ++ [at_], needs0 ++ needs1 ++ needs2 ++ needs3)
    else
      let g ← match n.sub.bind (findFlow flows) with
        | some g => pure g
        | none => throw s!"flow {f.name}, node {n.name}: its flow doesn't exist"
      let mut arms : List String := []
      for (c, ct) in n.out.toList do
        let cls ← caseClass c ct
        arms := arms ++ (if ct == Ty.unit then [s!"case Ended(case={pyString c}):"] ++ indent [s!"output = {cls}()"]
          else [s!"case Ended(case={pyString c}, value=value):"] ++ indent [s!"output = {cls}(value)"])
      let at_ := [s!"def {atFn n}(input: {inT}) -> Rest:"] ++ indent (
        [s!"rest = {subModule g}.run(input)", "match rest:"] ++ indent (arms ++ ["case _:"] ++ indent ["return rest"])
        ++ after)
      pure ([edges] ++ binds ++ [at_], needs1 ++ needs2 ++ needs3)

/-- The words of a text: each run of letters, digits and `_`. -/
def wordsIn (text : String) : List String :=
  let step (acc : List (List Char)) (c : Char) : List (List Char) :=
    if c.isAlphanum || c == '_' then
      match acc with
      | w :: rest => (c :: w) :: rest
      | [] => [[c]]
    else [] :: acc
  ((text.toList.foldl step [[]]).filter (!·.isEmpty)).map (fun w => String.ofList w.reverse)

def sortedNames (names : List String) : List String := (names.toArray.qsort (· < ·)).toList.eraseDups

/-- A flow's module, without its header: the text, and the runtime functions it calls. -/
def flowModule (flows : List Flow) (f : Flow) : M (String × List String) := do
  let start ← match f.node? f.start with
    | some s => pure s
    | none => throw s!"flow {f.name}: the start node {f.start} doesn't exist"
  match f.edges.find? (fun e => f.edges.any (fun d => d.name != e.name && bindFn d == bindFn e)) with
  | some e => throw s!"flow {f.name}: the edge {e.name} and another would both be the Python function {bindFn e}"
  | none => pure ()
  let mut blocks : List (List String) := []
  let mut needs : List String := []
  for n in f.nodes do
    let (bs, ns) ← nodeBlocks flows f n
    blocks := blocks ++ bs
    needs := needs ++ ns
  let inT ← tyName (inputHint start) start.inTy
  let goes := if start.kind == .handoff then s!"return HandedOff({pyString f.name}, {pyString start.name}, input)"
    else s!"return {atFn start}(input)"
  let run := [s!"def run(input: {inT}) -> Rest:",
    s!"    \"\"\"Runs {f.name} from its start, {start.name}, until the run rests.\"\"\"", "    " ++ goes]
  let binds := if f.edges.isEmpty then [] else
    [["# The bind of each edge, by the edge's name."] ++ ["_BINDS = {"] ++ indent (f.edges.map (fun e => s!"{pyString e.name}: {bindFn e},")) ++ ["}"]]
  let body := "\n\n\n".intercalate ((blocks ++ [run] ++ binds).map (fun b => "\n".intercalate b))
  let words := wordsIn body
  let nm ← get
  let typeNames := sortedNames ((nm.records.map (·.2) ++ nm.cases.map (·.2) ++ nm.unions.map (·.2)).filter words.contains)
  let runtime := sortedNames ((["Ended", "HandedOff", "NoEdge", "Rest"] ++ needs).filter words.contains)
  let subs := (f.nodes.filterMap (fun n => n.sub.bind (findFlow flows))).foldl
    (fun acc g => if acc.any (·.name == g.name) then acc else acc ++ [g]) []
  let subs := (subs.toArray.qsort (fun a b => flowModuleName a < flowModuleName b)).toList
  let imports := ["from __future__ import annotations", ""]
    ++ subs.map (fun g => s!"from . import {flowModuleName g} as {subModule g}")
    ++ [s!"from ._runtime import {", ".intercalate runtime}"]
    ++ (if typeNames.isEmpty then [] else [s!"from .types import {", ".intercalate typeNames}"])
  pure ("\n".intercalate imports ++ "\n\n\n" ++ body ++ "\n", sortedNames needs)

end Emit
