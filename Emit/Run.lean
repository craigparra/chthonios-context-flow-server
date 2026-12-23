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
  if ["types", "codec", "json", "sys", "re", "unittest", "pathlib", "bodies", "provided", "scalars"].contains s || pyKeywords.contains s then s ++ "_flow" else s

def edgesFn (n : Node) : String := s!"_edges_of_{nodeFn n}"
def bindFn (e : Edge) : String := s!"_bind_{snake e.name}"
/-- The name a module knows another flow's module by. -/
def subModule (g : Flow) : String := s!"_{flowModuleName g}"
def atFn (n : Node) : String := s!"_at_{nodeFn n}"

def refuseNode (f : Flow) (n : Node) (what : String) : M α :=
  throw s!"flow emit can't yet emit {what}: flow {f.name}, node {n.name}"

def refuseEdge (f : Flow) (e : Edge) (what : String) : M α :=
  throw s!"flow emit can't yet emit {what}: flow {f.name}, edge {e.name}"

/-- What a flow's run carries from node to node. -/
structure FlowNeeds where
  /-- It has an edge with a bound. -/
  budget : Bool := false
  /-- It, or a flow it runs, has an effect or relation node. -/
  supplied : Bool := false
  /-- It, or a flow it runs, calls a provided interface. -/
  provided : Bool := false

def FlowNeeds.any (n : FlowNeeds) : Bool := n.budget || n.supplied || n.provided

/-- Whether the node's output comes from the caller. -/
def isSupplied (n : Node) : Bool := n.kind == .effect || n.kind == .relation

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

/-- Every expression `_at_<node>` evaluates: the node's own, and those of the edges that leave it. -/
def nodeExprs (f : Flow) (n : Node) : List Expr :=
  (if n.kind == .function then n.transform.toList else if n.kind == .effect || n.kind == .relation then n.ensures.toList else [])
  ++ (f.edges.filter (·.src == n.name)).flatMap (fun e => e.guard.toList ++ [e.bind] ++ e.each.toList)

/-- `_at_<node>`'s lines, which rest at a call no interface answers when the node makes one. -/
def restingAt (f : Flow) (n : Node) (lines : List String) : List String :=
  if callsAny (nodeExprs f n) then
    ["try:"] ++ indent lines ++ ["except NoAnswer as lacking:",
      s!"    return UnansweredCall({pyString f.name}, {pyString n.name}, lacking.interface, lacking.arguments)"]
  else lines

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
  let head := s!"def {edgesFn n}(input: {inT}, output: {outT}{takesProvided (guardsOf f n)}) -> list[str]:"
  if arms.isEmpty then pure ([head] ++ indent ["return []"], needs)
  else pure ([head] ++ indent (["edges = []", "match output:"] ++ indent arms ++ ["return edges"]), needs)

def eachFn (e : Edge) : String := s!"_each_{snake e.name}"

/-- What an `each` edge runs: its flow, that flow's start node, and the type of an element. -/
def eachParts (flows : List Flow) (f : Flow) (n : Node) (ct : Ty) (e : Edge) (ex : Expr) : M (Flow × Node × Ty) := do
  let g ← match e.via.bind (findFlow flows) with
    | some g => pure g
    | none => throw s!"flow {f.name}, edge {e.name}: its flow doesn't exist"
  let start ← match g.node? g.start with
    | some s => pure s
    | none => throw s!"flow {g.name}: the start node {g.start} doesn't exist"
  match typeOf (edgeCtx n ct) none ex with
  | .ok (.list et) => pure (g, start, et)
  | _ => throw s!"flow {f.name}, edge {e.name}: its each isn't a list"

/-- The flows `f` runs that need something supplied, each once, in the file's order. -/
def suppliedSubs (flows : List Flow) (f : Flow) : List Flow :=
  let named := f.nodes.filterMap (·.sub) ++ f.edges.filterMap (·.via)
  flows.filter (fun g => named.contains g.name && (flowNeeds flows g).supplied)

/-- The fields of a flow's `Supplied`: each effect or relation node, then each flow it runs that has one. -/
def suppliedFields (flows : List Flow) (f : Flow) : List (String × (Node ⊕ Flow)) :=
  let nodes := f.nodes.filter isSupplied
  let subs := suppliedSubs flows f
  (distinct (nodes.map nodeFn ++ subs.map flowModuleName)).zip (nodes.map Sum.inl ++ subs.map Sum.inr)

/-- The field of `Supplied` for a node of the flow. -/
def suppliedNodeField (flows : List Flow) (f : Flow) (name : String) : String :=
  (((suppliedFields flows f).find? (fun (_, x) => match x with
    | .inl n => n.name == name
    | .inr _ => false)).map (·.1)).getD name

/-- The field of `Supplied` for a flow the flow runs. -/
def suppliedFlowField (flows : List Flow) (f : Flow) (name : String) : String :=
  (((suppliedFields flows f).find? (fun (_, x) => match x with
    | .inl _ => false
    | .inr g => g.name == name)).map (·.1)).getD name

/-- What a flow passes to a flow it runs, after the input. -/
def subArgs (flows : List Flow) (f g : Flow) : String :=
  (if (flowNeeds flows g).supplied then s!", state.supplied.{suppliedFlowField flows f g.name}" else "")
  ++ (if (flowNeeds flows g).provided then ", provided=state.provided" else "")

/-- What `_at_<node>` does once it has `output`: end, follow the one edge, or rest for want of one. -/
def afterOutput (flows : List Flow) (f : Flow) (n : Node) : M (List String × List String) := do
  let target (name : String) (next : String) : M String := do
    match f.node? name with
    | some d => pure (if d.kind == .handoff then s!"return HandedOff({pyString f.name}, {pyString d.name}, {next})"
        else s!"return Goto({atFn d}, {next})")
    | none => throw s!"flow {f.name}: no node {name}"
  let flowName := pyString f.name
  let nodeName := pyString n.name
  let cases := n.outW.toList
  let waits := fun (c : String) => n.gathers.isSome && c == "Wait"
  let isEnd := fun (c : String) => waits c || n.ends.contains c
  let ended (c : String) (ct : Ty) : String :=
    if waits c then s!"return Waiting({flowName}, {nodeName})"
    else s!"return Ended({flowName}, {nodeName}, {pyString c}, {if ct == Ty.unit then "None" else "output.value"})"
  if cases.all (fun (c, _) => isEnd c) then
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
      if isEnd c then
        lines := lines ++ [s!"if isinstance(output, {← caseClass c ct}):"] ++ indent [ended c ct]
    lines := lines ++ [s!"edges = {edgesFn n}(input, output{givesProvided (guardsOf f n)})"]
    for (c, ct) in cases do
      for e in edgesOn f n c do
        let bound := s!"{bindFn e}(input, output{givesProvided [e.bind]})"
        let goes ← match e.each, e.bound with
          | some ex, _ => do
            let (g, _, _) ← eachParts flows f n ct e ex
            let dst ← match f.node? e.dst with
              | some d => pure d
              | none => throw s!"flow {f.name}, edge {e.name}: no node {e.dst}"
            let (fromT, elemT) ← match dst.inTy with
              | .record (.cons "from" ft (.cons "results" (.list rt) .nil)) => pure (ft, rt)
              | other => throw s!"flow {f.name}, node {dst.name}: a gathering node takes from and results, not {other.show}"
            let rcases ← match elemT.optOf? with
              | some (.union cs) => pure cs.toList
              | _ => throw s!"flow {f.name}, node {dst.name}: its results aren't optional cases"
            let mut arms : List String := []
            for (rc, rct) in rcases do
              let cls ← caseClass rc rct
              arms := arms ++ (if rct == Ty.unit then [s!"case Ended(case={pyString rc}):", s!"    results.append({cls}())"]
                else [s!"case Ended(case={pyString rc}, value=value):", s!"    results.append({cls}(value))"])
            let dstFs ← match dst.inTy with
              | .record fs => pure fs
              | _ => pure Fields.nil
            let dstT ← tyName (inputHint dst) dst.inTy
            let from_ ← if fromT == Ty.unit then do pure s!"{← tyName (dstT ++ "From") fromT}()" else pure "output.value"
            let sup := subArgs flows f g
            pure ([ "results = []", s!"for it in {eachFn e}(input, output{givesProvided [ex]}):"] ++ indent (
                [s!"rest = {subModule g}.run({bindFn e}(input, output, it{givesProvided [e.bind]}){sup})", "match rest:"] ++ indent (arms ++
                  ["case NoEdge() | UnansweredCall():", "    return rest", "case _:", "    results.append(None)"]))
              ++ [← target e.dst s!"{dstT}({pyField dstFs "from"}={from_}, {pyField dstFs "results"}=results)"])
          | none, bound? => match bound? with
            | none => do pure [← target e.dst bound]
            | some _ => do
              let other ← match e.otherwise with
                | some o => target o "next_input"
                | none => throw s!"flow {f.name}, edge {e.name}: it has a bound and no otherwise"
              pure ([s!"next_input = {bound}", s!"if state.budget[{pyString e.name}] == 0:"] ++ indent [other]
                ++ [s!"state.budget[{pyString e.name}] -= 1", ← target e.dst "next_input"])
        lines := lines ++ [s!"if edges == [{pyString e.name}]:"] ++ indent goes
    pure (lines ++ [s!"return NoEdge({flowName}, {nodeName}, output, edges)"], needs)

/-- `_bind_<edge>` for each edge that leaves `n`: the input of the node the edge leads to. -/
def bindFunctions (flows : List Flow) (f : Flow) (n : Node) (inT outT : String) : M (List (List String) × List String) := do
  let mut blocks : List (List String) := []
  let mut needs : List String := []
  for (c, ct) in n.out.toList do
    for e in edgesOn f n c do
      let names := (if ct == Ty.unit then [] else [("out", "out")]) ++ [("in", "input")]
      match e.each with
      | none =>
        let dst ← match f.node? e.dst with
          | some d => pure d
          | none => throw s!"flow {f.name}, edge {e.name}: no node {e.dst}"
        let (cb, sc) ← located s!"flow {f.name}, edge {e.name}"
          ((compile (edgeCtx n ct) dst.inTy e.bind).run (Scope.start (← get) f n names))
        needs := needs ++ sc.needs
        let out := if sc.refs.contains "out" then ["out = output.value"] else []
        let dstT ← tyName (inputHint dst) dst.inTy
        blocks := blocks ++ [[s!"def {bindFn e}(input: {inT}, output: {outT}{takesProvided [e.bind]}) -> {dstT}:"]
          ++ indent (out ++ cb.stmts ++ [s!"return {cb.expr}"])]
      | some ex =>
        let (_, start, et) ← eachParts flows f n ct e ex
        let (cx, sx) ← located s!"flow {f.name}, edge {e.name}"
          ((compile (edgeCtx n ct) (.list et) ex).run (Scope.start (← get) f n names))
        let (cb, sc) ← located s!"flow {f.name}, edge {e.name}"
          ((compile (("it", et) :: edgeCtx n ct) start.inTy e.bind).run (Scope.start (← get) f n (("it", "it") :: names)))
        needs := needs ++ sx.needs ++ sc.needs
        let outOf := fun (sc : Scope) => if sc.refs.contains "out" then ["out = output.value"] else []
        let etT ← tyName (camel e.name ++ "Item") et
        let startT ← tyName (inputHint start) start.inTy
        blocks := blocks ++ [
          [s!"def {eachFn e}(input: {inT}, output: {outT}{takesProvided [ex]}) -> list[{etT}]:",
           "    \"\"\"What " ++ docText e.name ++ " runs " ++ docText (e.via.getD "") ++ " for, once each.\"\"\""]
            ++ indent (outOf sx ++ cx.stmts ++ [s!"return {cx.expr}"]),
          [s!"def {bindFn e}(input: {inT}, output: {outT}, it: {etT}{takesProvided [e.bind]}) -> {startT}:"]
            ++ indent (outOf sc ++ cb.stmts ++ [s!"return {cb.expr}"])]
  pure (blocks, needs)

def ensuresFn (n : Node) : String := s!"_ensures_{nodeFn n}"

/-- `_ensures_<node>`: whether an output keeps the node's `ensures`, for an input. -/
def ensuresFunction (f : Flow) (n : Node) (inT outT : String) : M (List String × List String) := do
  let head := s!"def {ensuresFn n}(input: {inT}, output: {outT}{takesProvided n.ensures.toList}) -> bool:"
  match n.ensures with
  | none => pure ([head, s!"    \"\"\"{n.name} promises nothing of its output.\"\"\"", "    return True"], [])
  | some ens => do
    let (c, sc) ← located s!"flow {f.name}, node {n.name}"
      ((compile [("out", .union n.outW), ("in", n.inTy)] .bool ens).run
        (Scope.start (← get) f n [("out", "output"), ("in", "input")]))
    pure ([head, "    \"\"\"Whether an output keeps what " ++ n.name ++ " promises: " ++ docText n.ensuresText ++ "\"\"\""]
      ++ indent (c.stmts ++ [s!"return {c.expr}"]), sc.needs)

/-- `Supplied`, and `bodies`, which fills one from the body files. -/
def suppliedBlocks (flows : List Flow) (f : Flow) : M (List (List String)) := do
  let fields := suppliedFields flows f
  if fields.isEmpty then return []
  let mut lines : List String := []
  let mut fills : List String := []
  for (name, x) in fields do
    match x with
    | .inl n =>
      lines := lines ++ [s!"{name}: Callable[[{← tyName (inputHint n) n.inTy}], {← tyName (outputHint n) (.union n.outW)} | None]"]
      fills := fills ++ [s!"{name}=_bodies.{nodeFn n},"]
    | .inr g =>
      lines := lines ++ [s!"{name}: {subModule g}.Supplied"]
      fills := fills ++ [s!"{name}={subModule g}.bodies(),"]
  pure [["@dataclass(frozen=True)", "class Supplied:",
      s!"    \"\"\"What the caller supplies to {f.name}: a function for each effect or relation node. One may return None,",
      "    for no answer.\"\"\"", ""] ++ indent lines,
    ["def bodies() -> Supplied:", s!"    \"\"\"What the body files under bodies/ supply.\"\"\"", "    return Supplied("]
      ++ indent (indent fills) ++ ["    )"]]

/-- Everything a module holds for one node. -/
def nodeBlocks (flows : List Flow) (f : Flow) (n : Node) : M (List (List String) × List String) := do
  match n.kind with
  | .handoff => pure ([], [])
  | .effect | .relation => do
    let inT ← tyName (inputHint n) n.inTy
    let outT ← tyName (outputHint n) (.union n.outW)
    let (ens, needs0) ← ensuresFunction f n inT outT
    let (edges, needs1) ← edgesFunction f n inT outT
    let (after, needs2) ← afterOutput flows f n
    let (binds, needs3) ← bindFunctions flows f n inT outT
    let isCase := s!"is_a(output, {outT})"
    let broken := s!"raise ContractBroken({pyString f.name}, {pyString n.name}, input, output)"
    let at_ := [s!"def {atFn n}(input: {inT}, state: _State) -> Rest | Goto:"] ++ indent (
      [s!"output = state.supplied.{suppliedNodeField flows f n.name}(input)", "if output is None:",
       s!"    return Unanswered({pyString f.name}, {pyString n.name}, input)"] ++ restingAt f n (
       [s!"if not {isCase} or not {ensuresFn n}(input, output{givesProvided n.ensures.toList}):", "    " ++ broken] ++ after))
    pure ([ens, edges] ++ binds ++ [at_], needs0 ++ needs1 ++ needs2 ++ needs3)
  | .function | .flow => do
    let inT ← tyName (inputHint n) n.inTy
    let outT ← tyName (outputHint n) (.union n.outW)
    let (edges, needs1) ← edgesFunction f n inT outT
    let (after, needs2) ← afterOutput flows f n
    let (binds, needs3) ← bindFunctions flows f n inT outT
    let st := if (flowNeeds flows f).any then ", state: _State" else ""
    if n.kind == .function then
      let (fn, needs0) ← nodeFunction f n
      let at_ := [s!"def {atFn n}(input: {inT}{st}) -> Rest | Goto:"]
        ++ indent (restingAt f n ([s!"output = {nodeFn n}(input{givesProvided n.transform.toList})"] ++ after))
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
      let at_ := [s!"def {atFn n}(input: {inT}{st}) -> Rest | Goto:"] ++ indent (
        [s!"rest = {subModule g}.run(input{subArgs flows f g})", "match rest:"] ++ indent (arms ++ ["case _:"] ++ indent ["return rest"])
        ++ restingAt f n after)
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
  let fn := flowNeeds flows f
  let st := if fn.any then ", state" else ""
  let budget := "{" ++ ", ".intercalate ((f.edges.filter (·.bound.isSome)).map (fun e => s!"{pyString e.name}: {e.bound.getD 0}")) ++ "}"
  let goes := if start.kind == .handoff then [s!"return HandedOff({pyString f.name}, {pyString start.name}, input)"]
    else (if fn.any then [s!"state = _State({", ".intercalate ((if fn.budget then [s!"budget={budget}"] else [])
        ++ (if fn.supplied then ["supplied=bodies() if supplied is None else supplied"] else [])
        ++ (if fn.provided then ["provided=Standard() if provided is None else provided"] else []))})"] else [])
      ++ [s!"step = {atFn start}(input{st})", "while isinstance(step, Goto):", s!"    step = step.at(step.input{st})", "return step"]
  let params := (if fn.supplied then ", supplied: Supplied | None = None" else "")
    ++ (if fn.provided then ", provided: Provided | None = None" else "")
  let lead := s!"Runs {f.name} from its start, {start.name}, until the run rests."
  let supDoc := "`supplied` answers for each effect and relation node. Without it, the body files do."
  let proDoc := "`provided` answers each provided interface. Without it, Standard does, where it has a default."
  let doc := match fn.supplied, fn.provided with
    | false, false => [s!"    \"\"\"{lead}\"\"\""]
    | true, false =>
      [s!"    \"\"\"Runs {f.name} from its start, {start.name}, until the run rests. `supplied` answers for each effect and",
       "    relation node. Without it, the body files do.\"\"\""]
    | false, true => [s!"    \"\"\"{lead}", "    " ++ proDoc ++ "\"\"\""]
    | true, true => [s!"    \"\"\"{lead}", "    " ++ supDoc, "    " ++ proDoc ++ "\"\"\""]
  let run := [s!"def run(input: {inT}{params}) -> Rest:"] ++ doc ++ indent goes
  let supplied ← suppliedBlocks flows f
  let state := if fn.any then
      [["@dataclass", "class _State:", s!"    \"\"\"What one run of {f.name} carries from node to node.\"\"\"", ""]
        ++ indent ((if fn.budget then ["budget: dict[str, int]"] else []) ++ (if fn.supplied then ["supplied: Supplied"] else [])
          ++ (if fn.provided then ["provided: Provided"] else []))]
    else []
  blocks := supplied ++ state ++ blocks
  let binds := if f.edges.isEmpty then [] else
    [["# The bind of each edge, by the edge's name."] ++ ["_BINDS = {"] ++ indent (f.edges.map (fun e => s!"{pyString e.name}: {bindFn e},")) ++ ["}"]]
  let body := "\n\n\n".intercalate ((blocks ++ [run] ++ binds).map (fun b => "\n".intercalate b))
  let words := wordsIn body
  let nm ← get
  let typeNames := sortedNames (nm.typeNames.filter words.contains)
  let runtime := sortedNames ((["ContractBroken", "is_a", "Ended", "Goto", "HandedOff", "NoAnswer", "NoEdge", "Rest", "Unanswered", "UnansweredCall", "Waiting"] ++ needs).filter words.contains)
  let subs := ((f.nodes.filterMap (·.sub) ++ f.edges.filterMap (·.via)).filterMap (findFlow flows)).foldl
    (fun acc g => if acc.any (·.name == g.name) then acc else acc ++ [g]) []
  let subs := (subs.toArray.qsort (fun a b => flowModuleName a < flowModuleName b)).toList
  let imports := ["from __future__ import annotations", ""]
    ++ (if fn.any then ["from dataclasses import dataclass"] else [])
    ++ (if words.contains "Callable" then ["from typing import Callable"] else [])
    ++ (if fn.any then [""] else [])
    ++ subs.map (fun g => s!"from . import {flowModuleName g} as {subModule g}")
    ++ (if f.nodes.any isSupplied then [s!"from .bodies import {flowModuleName f} as _bodies"] else [])
    ++ [s!"from ._runtime import {", ".intercalate runtime}"]
    ++ (if fn.provided then ["from .provided import Provided, Standard"] else [])
    ++ (if typeNames.isEmpty then [] else [s!"from .types import {", ".intercalate typeNames}"])
  pure ("\n".intercalate imports ++ "\n\n\n" ++ body ++ "\n", sortedNames needs)

end Emit
