import Emit.Rs.Expr
import Emit.Boundary
/-!
A flow as a Rust module: a function for each function node, and `run`, which follows the graph as `exec` does.

For each node, `edges_of_<node>` gives the edges whose guards hold for an output, and `bind_<edge>` gives the input
of the node an edge leads to. `run` holds the node the run is at and its input, and goes where the one edge leads. A
run rests where a case ends it, at a handoff, or where no one edge holds.
-/
namespace Emit.Rs
open Flow

/-- A name that is a module's and its file's: the four words Rust can't write as a raw identifier gain their line
here, before the names are made distinct, so that the module and the file have one name. -/
def pathWord (s : String) : String := if ["self", "Self", "super", "crate"].contains s then s ++ "_" else s

/-- Each flow of a package, with the module it is written to. Two flows never share one. -/
def flowMods (flows : List Flow) : List (String × String) :=
  (flows.map (·.name)).zip (distinctBy "_" (flows.map (fun f => pathWord (snake f.name))))

def flowMod (mods : List (String × String)) (name : String) : String := (mods.lookup name).getD (snake name)

/-- Each node of a flow, with its name in the names of the flow's functions. Two nodes never share one. -/
def nodeNames (f : Flow) : List (String × String) :=
  (f.nodes.map (·.name)).zip (distinctBy "_" (f.nodes.map (fun n => pathWord (snake n.name))))

def nodeName (f : Flow) (n : Node) : String := ((nodeNames f).lookup n.name).getD (snake n.name)

def edgeNames (f : Flow) : List (String × String) :=
  (f.edges.map (·.name)).zip (distinctBy "_" (f.edges.map (fun e => snake e.name)))

def edgeName (f : Flow) (e : Edge) : String := ((edgeNames f).lookup e.name).getD (snake e.name)

def nodeFn (f : Flow) (n : Node) : String := s!"node_{nodeName f n}"
def edgesFn (f : Flow) (n : Node) : String := s!"edges_of_{nodeName f n}"
def ensuresFn (f : Flow) (n : Node) : String := s!"ensures_{nodeName f n}"
def bindFn (f : Flow) (e : Edge) : String := s!"bind_{edgeName f e}"
def eachFn (f : Flow) (e : Edge) : String := s!"each_{edgeName f e}"

/-- Each effect or relation node of a package, with its method of `Supplied`. -/
def suppliedMethods (flows : List Flow) : List ((String × String) × String) :=
  let mods := flowMods flows
  let all := flows.flatMap (fun f => (f.nodes.filter isSupplied).map (fun n => (f, n)))
  (all.map (fun (f, n) => (f.name, n.name))).zip
    (distinctBy "_" (all.map (fun (f, n) => s!"{flowMod mods f.name}_{nodeName f n}")))

def suppliedMethod (flows : List Flow) (f : Flow) (n : Node) : String :=
  ((suppliedMethods flows).lookup (f.name, n.name)).getD s!"{snake f.name}_{snake n.name}"

def refuseNode (f : Flow) (n : Node) (what : String) : M α :=
  throw s!"flow emit has no Rust for {what}, which the checker never lets through: a fault in the generator: flow {f.name}, node {n.name}"

/-- A function's lines: its doc, its signature, its body. -/
def function (doc : String) (head : String) (body : List String) : List String :=
  [s!"/// {docText doc}", head ++ " {"] ++ indent body ++ ["}"]

def refIn : String × Code := ("in", { expr := "v_in", kind := .ref })
def refOut : String × Code := ("out", { expr := "v_out", kind := .ref })

/-- `edges_of_<node>`: the names of the edges whose guards hold. -/
def edgesFunction (f : Flow) (n : Node) (inT outT : String) : M (List String) := do
  let mut arms : List String := []
  let mut skipped := false
  for (c, ct) in n.outW.toList do
    let es := edgesOn f n c
    if es.isEmpty then
      skipped := true
      continue
    let mut body : List String := []
    for e in es do
      match e.guard with
      | none => body := body ++ [s!"edges.push({rsString e.name});"]
      | some g =>
        let (cg, _) ← located s!"flow {f.name}, edge {e.name}"
          ((compile (edgeCtx n ct) .bool g).run (Scope.start n [refOut, refIn]))
        body := body ++ ["{"] ++ indent (cg.stmts ++ ["if (" ++ cg.owned .bool ++ ") {", s!"    edges.push({rsString e.name});", "}"]) ++ ["}"]
    let pattern ← casePattern (outputHint n) n.outW c "v_out"
    arms := arms ++ [pattern ++ " => {"] ++ indent ((if ct == Ty.unit then ["let v_out = &rt::Unit;"] else []) ++ body) ++ ["}"]
  let head := s!"pub fn {edgesFn f n}(v_in: &{inT}, output: &{outT}, cx: &Context) -> Result<Vec<&'static str>, NoAnswer>"
  let doc := s!"The edges that leave {n.name} for an output: each whose guard holds."
  if arms.isEmpty then pure (function doc head ["Ok(Vec::new())"])
  else pure (function doc head (["let mut edges = Vec::new();", "match output {"] ++ indent (arms ++ (if skipped then ["_ => {}"] else []))
    ++ ["}", "Ok(edges)"]))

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

/-- `bind_<edge>` for each edge that leaves `n`: the input of the node the edge leads to. -/
def bindFunctions (flows : List Flow) (f : Flow) (n : Node) (inT : String) : M (List (List String)) := do
  let mut blocks : List (List String) := []
  for (c, ct) in n.out.toList do
    let payT ← tyName (camel c ++ "Value") ct
    for e in edgesOn f n c do
      match e.each with
      | none =>
        let dst ← match f.node? e.dst with
          | some d => pure d
          | none => throw s!"flow {f.name}, edge {e.name}: no node {e.dst}"
        let dstT ← tyName (inputHint dst) dst.inTy
        let body ← bodyOf f n s!"edge {e.name}" (edgeCtx n ct) dst.inTy e.bind [refOut, refIn]
        blocks := blocks ++ [function s!"What the edge {e.name} gives {dst.name}, from the input and output of {n.name}."
          s!"pub fn {bindFn f e}(v_in: &{inT}, v_out: &{payT}, cx: &Context) -> Result<{dstT}, NoAnswer>" body]
      | some ex =>
        let (g, start, et) ← eachParts flows f n ct e ex
        let etT ← tyName (camel e.name ++ "Item") et
        let startT ← tyName (inputHint start) start.inTy
        let items ← bodyOf f n s!"edge {e.name}" (edgeCtx n ct) (.list et) ex [refOut, refIn]
        let body ← bodyOf f n s!"edge {e.name}" (("it", et) :: edgeCtx n ct) start.inTy e.bind
          [("it", { expr := "v_it", kind := .ref }), refOut, refIn]
        blocks := blocks ++ [
          function s!"What the edge {e.name} runs {g.name} for, once each."
            s!"pub fn {eachFn f e}(v_in: &{inT}, v_out: &{payT}, cx: &Context) -> Result<Vec<{etT}>, NoAnswer>" items,
          function s!"What the edge {e.name} gives {g.name} for one of them."
            s!"pub fn {bindFn f e}(v_in: &{inT}, v_out: &{payT}, v_it: &{etT}, cx: &Context) -> Result<{startT}, NoAnswer>" body]
  pure blocks

/-- `ensures_<node>`: whether an output keeps the node's `ensures`, for an input. -/
def ensuresFunction (f : Flow) (n : Node) (inT outT : String) : M (List String) := do
  let head := s!"pub fn {ensuresFn f n}(v_in: &{inT}, v_out: &{outT}, cx: &Context) -> Result<bool, NoAnswer>"
  match n.ensures with
  | none => pure (function s!"{n.name} promises nothing of its output." head ["Ok(true)"])
  | some ens => do
    let body ← bodyOf f n s!"node {n.name}" [("out", .union n.outW), ("in", n.inTy)] .bool ens [refOut, refIn]
    pure (function s!"Whether an output keeps what {n.name} promises: {n.ensuresText}" head body)

/-- Where a run is, as `run` holds it: the variant of `At` for each node that isn't a handoff. -/
def atOf (f : Flow) (name : String) : String :=
  s!"At::N{(f.nodes.findIdx? (·.name == name)).getD 0}"

/-- The lines that rest at a call no interface answers, or give what was computed. -/
def orRest (f : Flow) (n : Node) (call : String) : String :=
  "match " ++ call ++ " { Ok(given) => given, Err(lack) => return Ok(lack.at(FLOW, " ++ rsString n.name ++ ")) }"

/-- What `run` does at a node once it has `output`: end, follow the one edge, or rest for want of one. -/
def afterOutput (flows : List Flow) (mods : List (String × String)) (f : Flow) (n : Node) : M (List String) := do
  let node := rsString n.name
  let target (name : String) (next : String) : M (List String) := do
    match f.node? name with
    | some d =>
      if d.kind == .handoff then do
        let v ← heldOf (inputHint d) d.inTy
        pure [s!"return Ok(Rest::HandedOff " ++ "{ " ++ s!"flow: FLOW, node: {rsString d.name}, input: Held::{v}({next})" ++ " });"]
      else pure [s!"at = {atOf f d.name}({next});", "continue;"]
    | none => throw s!"flow {f.name}: no node {name}"
  let cases := n.outW.toList
  if cases.isEmpty then refuseNode f n "a node with no cases"
  let waits := fun (c : String) => n.gathers.isSome && c == "Wait"
  let outV ← heldOf (outputHint n) (.union n.outW)
  let mut arms : List String := []
  for (c, ct) in cases do
    let pattern ← casePattern (outputHint n) n.outW c (if waits c || n.ends.contains c then "value" else "v_out")
    if waits c then
      arms := arms ++ [pattern ++ " => return Ok(Rest::Waiting { flow: FLOW, node: " ++ node ++ " }),"]
    else if n.ends.contains c then
      let value ← if ct == Ty.unit then pure "None" else do pure s!"Some(Held::{← heldOf (camel c ++ "Value") ct}(value.clone()))"
      arms := arms ++ [pattern ++ " => return Ok(Rest::Ended { flow: FLOW, node: " ++ node ++ s!", case: {rsString c}, value: {value}" ++ " }),"]
    else
      let mut lines : List String := (if ct == Ty.unit then ["let v_out = &rt::Unit;"] else [])
        ++ ["let edges = " ++ orRest f n s!"{edgesFn f n}(&input, &output, cx)" ++ ";"]
      for e in edgesOn f n c do
        let goes ← match e.each, e.bound with
          | some ex, _ => do
            let (g, _, _) ← eachParts flows f n ct e ex
            let dst ← match f.node? e.dst with
              | some d => pure d
              | none => throw s!"flow {f.name}, edge {e.name}: no node {e.dst}"
            let (dstFs, fromT, elemT) ← match dst.inTy with
              | .record (.cons "from" ft (.cons "results" (.list rt) .nil)) =>
                pure (Fields.cons "from" ft (.cons "results" (.list rt) .nil), ft, rt)
              | other => throw s!"flow {f.name}, node {dst.name}: a gathering node takes from and results, not {other.show}"
            let rcs ← match elemT.optOf? with
              | some (.union cs) => pure cs
              | _ => throw s!"flow {f.name}, node {dst.name}: its results aren't optional cases"
            let mut rarms : List String := []
            for (rc, rct) in rcs.toList do
              if rct == Ty.unit then
                rarms := rarms ++ ["Rest::Ended { case: " ++ rsString rc ++ ", value: None, .. } => results.push(Some(" ++ (← caseOf (inputHint dst ++ "Result") rcs rc none) ++ ")),"]
              else
                let v ← heldOf (camel rc ++ "Value") rct
                rarms := rarms ++ ["Rest::Ended { case: " ++ rsString rc ++ s!", value: Some(Held::{v}(value)), .. " ++ "} => results.push(Some("
                  ++ (← caseOf (inputHint dst ++ "Result") rcs rc (some "value")) ++ ")),"]
            let dstT ← tyName (inputHint dst) dst.inTy
            let elemName ← tyName (inputHint dst ++ "Result") elemT
            let from_ := if fromT == Ty.unit then "rt::Unit" else "v_out.clone()"
            pure (["let items = " ++ orRest f n s!"{eachFn f e}(&input, v_out, cx)" ++ ";",
                s!"let mut results: Vec<{elemName}> = Vec::new();", "for item in items.iter() {"]
              ++ indent (["let given = " ++ orRest f n s!"{bindFn f e}(&input, v_out, item, cx)" ++ ";",
                s!"match super::{ident (flowMod mods g.name)}::run(&given, cx)? " ++ "{"]
                ++ indent (rarms ++ ["rest @ (Rest::NoEdge { .. } | Rest::UnansweredCall { .. }) => return Ok(rest),", "_ => results.push(None),"]) ++ ["}"])
              ++ ["}"] ++ (← target e.dst (dstT ++ " { " ++ s!"{rsField dstFs "from"}: {from_}, {rsField dstFs "results"}: results" ++ " }")))
          | none, bound? => do
            let next := "let next = " ++ orRest f n s!"{bindFn f e}(&input, v_out, cx)" ++ ";"
            match bound? with
            | none => do pure ([next] ++ (← target e.dst "next"))
            | some _ => do
              let other ← match e.otherwise with
                | some o => target o "next"
                | none => throw s!"flow {f.name}, edge {e.name}: it has a bound and no otherwise"
              pure ([next, s!"if budget_{edgeName f e} == 0 " ++ "{"] ++ indent other ++ ["}", s!"budget_{edgeName f e} -= 1;"] ++ (← target e.dst "next"))
        lines := lines ++ [s!"if edges == [{rsString e.name}] " ++ "{"] ++ indent goes ++ ["}"]
      lines := lines ++ ["return Ok(Rest::NoEdge { flow: FLOW, node: " ++ node ++ s!", output: Held::{outV}(output.clone()), matching: edges" ++ " });"]
      arms := arms ++ [pattern ++ " => {"] ++ indent lines ++ ["}"]
  pure (["match &output {"] ++ indent arms ++ ["}"])

/-- Everything a module holds for one node: its functions, and its arm of `run`. -/
def nodeBlocks (flows : List Flow) (mods : List (String × String)) (f : Flow) (n : Node) : M (List (List String) × List String) := do
  match n.kind with
  | .handoff => pure ([], [])
  | _ => do
    let inT ← tyName (inputHint n) n.inTy
    let outT ← tyName (outputHint n) (.union n.outW)
    let edges ← edgesFunction f n inT outT
    let binds ← bindFunctions flows f n inT
    let after ← afterOutput flows mods f n
    let node := rsString n.name
    match n.kind with
    | .effect | .relation => do
      let ens ← ensuresFunction f n inT outT
      let inV ← heldOf (inputHint n) n.inTy
      let arm := [s!"let output = match cx.supplied.{suppliedMethod flows f n}(&input)? " ++ "{", "    Some(output) => output,",
        "    None => return Ok(Rest::Unanswered { flow: FLOW, node: " ++ node ++ s!", input: Held::{inV}(input)" ++ " }),", "};",
        s!"match {ensuresFn f n}(&input, &output, cx) " ++ "{", "    Ok(true) => {}",
        "    Ok(false) => return Err(Fault::ContractBroken { flow: FLOW, node: " ++ node ++ " }),",
        "    Err(lack) => return Ok(lack.at(FLOW, " ++ node ++ ")),", "}"] ++ after
      pure ([ens, edges] ++ binds, arm)
    | .function => do
      let tr ← match n.transform with
        | some tr => pure tr
        | none => throw s!"flow {f.name}: the node {n.name} is a function with nothing to compute"
      let body ← bodyOf f n s!"node {n.name}" (nodeCtx n) (.union n.outW) tr [refIn]
      let fn := function s!"The node {n.name}." s!"pub fn {nodeFn f n}(v_in: &{inT}, cx: &Context) -> Result<{outT}, NoAnswer>" body
      pure ([fn, edges] ++ binds, ["let output = " ++ orRest f n s!"{nodeFn f n}(&input, cx)" ++ ";"] ++ after)
    | _ => do
      let g ← match n.sub.bind (findFlow flows) with
        | some g => pure g
        | none => throw s!"flow {f.name}, node {n.name}: its flow doesn't exist"
      let mut arms : List String := []
      for (c, ct) in n.out.toList do
        if ct == Ty.unit then
          arms := arms ++ ["Rest::Ended { case: " ++ rsString c ++ ", value: None, .. } => " ++ (← caseOf (outputHint n) n.outW c none) ++ ","]
        else
          let v ← heldOf (camel c ++ "Value") ct
          arms := arms ++ ["Rest::Ended { case: " ++ rsString c ++ s!", value: Some(Held::{v}(value)), .. " ++ "} => "
            ++ (← caseOf (outputHint n) n.outW c (some "value")) ++ ","]
      let arm := [s!"let output = match super::{ident (flowMod mods g.name)}::run(&input, cx)? " ++ "{"]
        ++ indent (arms ++ ["rest => return Ok(rest),"]) ++ ["};"] ++ after
      pure ([edges] ++ binds, arm)

/-- A flow's module, without its header. -/
def flowModule (flows : List Flow) (mods : List (String × String)) (f : Flow) : M String := do
  let start ← match f.node? f.start with
    | some s => pure s
    | none => throw s!"flow {f.name}: the start node {f.start} doesn't exist"
  let mut blocks : List (List String) := []
  let mut arms : List String := []
  let mut ats : List String := []
  for (n, i) in f.nodes.zipIdx do
    let (bs, arm) ← nodeBlocks flows mods f n
    blocks := blocks ++ bs
    if n.kind != .handoff then
      ats := ats ++ [s!"N{i}({← tyName (inputHint n) n.inTy}),"]
      arms := arms ++ [s!"At::N{i}(input) => " ++ "{"] ++ indent arm ++ ["}"]
  let inT ← tyName (inputHint start) start.inTy
  let budgets := (f.edges.filter (·.bound.isSome)).map (fun e => s!"let mut budget_{edgeName f e}: u64 = {e.bound.getD 0};")
  let body ← if start.kind == .handoff then do
      let v ← heldOf (inputHint start) start.inTy
      pure ["Ok(Rest::HandedOff { flow: FLOW, node: " ++ rsString start.name ++ s!", input: Held::{v}(input.clone())" ++ " })"]
    else pure (budgets ++ [s!"let mut at = {atOf f start.name}(input.clone());", "loop {", "    match at {"] ++ indent (indent arms) ++ ["    }", "}"])
  let atEnum := if ats.isEmpty then [] else [["/// Where a run is: a node, with its input.", "enum At {"] ++ indent ats ++ ["}"]]
  let run := function s!"Runs {f.name} from its start, {start.name}, until the run rests."
    s!"pub fn run(input: &{inT}, cx: &Context) -> Result<Rest, Fault>" body
  let head := [s!"//! The flow {docText f.name}: a function for each node and each edge, and `run`.",
    "#![allow(unused_variables, unused_mut, unused_parens, unused_imports, unused_assignments, dead_code, unreachable_code, non_snake_case)]", "",
    "use crate::rest::{Context, Fault, Held, NoAnswer, Rest};", "use crate::{ops, rt, types};", "",
    s!"/// The flow's name.", s!"pub const FLOW: &str = {rsString f.name};"]
  pure ("\n\n".intercalate ((head :: blocks ++ atEnum ++ [run]).map (fun b => "\n".intercalate b)) ++ "\n")

end Emit.Rs
