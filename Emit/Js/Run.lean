import Emit.Js.Codec
import Emit.Boundary
/-!
A flow as a JavaScript module: a function for each function node, the flow's graph as a table, and `run`.

The table has each node with its cases, and each case with the edges that leave on it: the guard, the bind and where
the edge leads. `$.run` in `runtime.js` follows the table as Lean's `exec` follows the flow.
-/
namespace Emit.Js
open Flow

/-- The file of each flow's module, without `.js`, and the name other modules know the module by. -/
def flowModules (emitted : List Flow) : List (String × String × String) :=
  let stems := distinct (emitted.map (fun f =>
    let s := kebab f.name
    if ["index", "runtime", "types", "codec", "provided", "bodies"].contains s then s ++ "-flow" else s))
  let names := distinct (emitted.map (fun f => safe (lowerCamel f.name))) ["codec", "runtime", "standard", "types"]
  (emitted.map (·.name)).zip (stems.zip names)

def flowStem (emitted : List Flow) (f : Flow) : String := (((flowModules emitted).lookup f.name).map (·.1)).getD (kebab f.name)
def flowJs (emitted : List Flow) (f : Flow) : String := (((flowModules emitted).lookup f.name).map (·.2)).getD (lowerCamel f.name)

/-- The file of each body of a flow, without `.js`. -/
def bodyStems (f : Flow) : List (String × String) :=
  let ns := f.nodes.filter isSupplied
  (ns.map (·.name)).zip (distinct (ns.map (fun n => kebab n.name)))

def bodyPath (emitted : List Flow) (f : Flow) (n : Node) : String :=
  s!"src/bodies/{flowStem emitted f}/{((bodyStems f).lookup n.name).getD (kebab n.name)}.js"

/-- The flows `f` runs, each once, in the file's order. -/
def subsOf (flows : List Flow) (f : Flow) : List Flow :=
  let named := f.nodes.filterMap (·.sub) ++ f.edges.filterMap (·.via)
  flows.filter (fun g => named.contains g.name)

/-- What a flow is supplied: a function for each effect or relation node, then what each flow it runs is supplied.
Each has its own name. -/
def suppliedKeys (flows : List Flow) (f : Flow) : List (String × String) × List (String × String) :=
  let nodes := f.nodes.filter isSupplied
  let subs := subsOf flows f
  let keys := distinct (nodes.map (nodeFn f) ++ subs.map (fun g => safe (lowerCamel g.name)))
  ((nodes.map (·.name)).zip (keys.take nodes.length), (subs.map (·.name)).zip (keys.drop nodes.length))

def nodeKey (flows : List Flow) (f : Flow) (n : Node) : String := (((suppliedKeys flows f).1.lookup n.name)).getD (nodeFn f n)
def subKey (flows : List Flow) (f : Flow) (g : String) : String := (((suppliedKeys flows f).2.lookup g)).getD (lowerCamel g)

/-- An object's lines: each member, with a comma after it. -/
def object (members : List (List String)) : List String :=
  ["{"] ++ indent (members.flatMap (fun m => match m.reverse with
    | [] => []
    | last :: before => before.reverse ++ [last ++ ","])) ++ ["}"]

/-- A member whose value is on several lines. -/
def member (name : String) (value : List String) : List String :=
  match value with
  | [] => []
  | first :: rest => [s!"{name}: {first}"] ++ rest

/-- A Map's lines, from the lines of each pair's key and value. -/
def mapOf (pairs : List (String × List String)) : List String :=
  if pairs.isEmpty then ["new Map()"]
  else ["new Map(["] ++ indent (pairs.flatMap (fun (k, v) => match v.reverse with
    | [] => []
    | last :: before => (match before.reverse with
      | [] => [s!"[{jsString k}, {last}],"]
      | first :: mid => [s!"[{jsString k}, {first}"] ++ mid ++ [last ++ "],"]))) ++ ["])"]

/-- Everything the table holds for one edge. -/
def edgeObject (flows : List Flow) (f : Flow) (n : Node) (ct : Ty) (e : Edge) : M (List String) := do
  let place := s!"flow {f.name}, edge {e.name}"
  let hint := camel e.name ++ "Record"
  let names := (if ct == Ty.unit then [] else [("out", "output.value")]) ++ [("in", "input")]
  let ctx := edgeCtx n ct
  let guard ← match e.guard with
    | none => pure "null"
    | some g => do pure s!"(input, output, provided) => {← compiled place hint names ctx .bool g}"
  let dst ← match f.node? e.dst with
    | some d => pure d
    | none => throw s!"flow {f.name}, edge {e.name}: no node {e.dst}"
  let plain := [s!"name: {jsString e.name}", s!"guard: {guard}", s!"to: {jsString e.dst}",
    s!"bound: {match e.bound with
      | some b => toString b
      | none => "null"}",
    s!"otherwise: {match e.otherwise with
      | some o => jsString o
      | none => "null"}"]
  match e.each with
  | none => do
    let bind ← compiled place hint names ctx dst.inTy e.bind
    pure (object ((plain ++ [s!"bind: (input, output, provided) => {bind}", "each: null"]).map (fun l => [l])))
  | some ex => do
    let g ← match e.via.bind (findFlow flows) with
      | some g => pure g
      | none => throw s!"flow {f.name}, edge {e.name}: its flow doesn't exist"
    let start ← match g.node? g.start with
      | some s => pure s
      | none => throw s!"flow {g.name}: the start node {g.start} doesn't exist"
    let et ← match typeOf ctx none ex with
      | .ok (.list et) => pure et
      | _ => throw s!"flow {f.name}, edge {e.name}: its each isn't a list"
    let each ← compiled place hint names ctx (.list et) ex
    let bind ← compiled place hint (("it", "it") :: names) (("it", et) :: ctx) start.inTy e.bind
    let (dstFs, fromT, elemT) ← match dst.inTy with
      | .record (.cons "from" ft (.cons "results" (.list rt) .nil)) => pure (Fields.cons "from" ft (.cons "results" (.list rt) .nil), ft, rt)
      | other => throw s!"flow {f.name}, node {dst.name}: a gathering node takes from and results, not {other.show}"
    let rcases ← match elemT.optOf? with
      | some (.union cs) => pure cs.toList
      | _ => throw s!"flow {f.name}, node {dst.name}: its results aren't optional cases"
    let results ← rcases.mapM (fun (rc, rct) => do
      let cls ← caseClass rc rct
      pure (rc, [if rct == Ty.unit then s!"() => new T.{cls}()" else s!"(value) => new T.{cls}(value)"]))
    let dstCls ← classOf (inputHint dst) dstFs
    let from_ ← if fromT == Ty.unit then do pure s!"new T.{← classOf (dstCls ++ "From") .nil}()" else pure "output.value"
    pure (object ((plain ++ [s!"bind: (input, output, provided, it) => {bind}",
        s!"each: (input, output, provided) => {each}", s!"via: () => sub_{subKey flows f g.name}.flow",
        s!"key: {jsString (subKey flows f g.name)}",
        "gather: (output, results) => new T." ++ dstCls ++ "({ " ++ s!"{jsField dstFs "from"}: {from_}, {jsField dstFs "results"}: results" ++ " })"]).map (fun l => [l])
      ++ [member "results" (mapOf results)]))

/-- Everything the table holds for one node. -/
def nodeObject (flows : List Flow) (f : Flow) (n : Node) : M (List String) := do
  if n.kind == .handoff then return ["{ kind: \"handoff\" }"]
  let place := s!"flow {f.name}, node {n.name}"
  let key := jsString s!"{f.name}/{n.name}"
  let kind := match n.kind with
    | .function => "function"
    | .effect => "effect"
    | .relation => "relation"
    | .flow => "flow"
    | .handoff => "handoff"
  let cases := n.outW.toList
  let waits := fun (c : String) => n.gathers.isSome && c == "Wait"
  let mut which : String := "undefined"
  for (c, ct) in cases.reverse do
    which := s!"output instanceof T.{← caseClass c ct} ? {jsString c} : {which}"
  let mut caseRows : List (String × List String) := []
  for (c, ct) in cases do
    let cls ← caseClass c ct
    let edges ← (edgesOn f n c).mapM (edgeObject flows f n ct)
    let edgeLines := if edges.isEmpty then ["[]"] else ["["] ++ indent (edges.flatMap (fun e => match e.reverse with
      | [] => []
      | last :: before => before.reverse ++ [last ++ ","])) ++ ["]"]
    caseRows := caseRows ++ [(c, object ([
      [s!"ends: {if n.ends.contains c && !waits c then "true" else "false"}"], [s!"waits: {if waits c then "true" else "false"}"],
      [if ct == Ty.unit then "value: () => null" else "value: (output) => output.value"],
      [if ct == Ty.unit then s!"make: () => new T.{cls}()" else s!"make: (value) => new T.{cls}(value)"],
      member "edges" edgeLines]))]
  let ensures ← match n.kind, n.ensures with
    | .effect, some ens | .relation, some ens => do
      pure s!"(input, output, provided) => {← compiled place (camel n.name ++ "Record") [("out", "output"), ("in", "input")] [("out", .union n.outW), ("in", n.inTy)] .bool ens}"
    | _, _ => pure "() => true"
  let own ← match n.kind with
    | .function => pure [s!"run: {nodeFn f n}"]
    | .flow => do
      let g ← match n.sub.bind (findFlow flows) with
        | some g => pure g
        | none => throw s!"flow {f.name}, node {n.name}: its flow doesn't exist"
      pure [s!"sub: () => sub_{subKey flows f g.name}.flow", s!"key: {jsString (subKey flows f g.name)}"]
    | _ => pure [s!"key: {jsString (nodeKey flows f n)}"]
  pure (object (([s!"kind: {jsString kind}"] ++ own ++ [s!"out: () => codec.outputs.get({key})", s!"ensures: {ensures}",
      s!"which: (output) => {which}"]).map (fun l => [l]) ++ [member "cases" (mapOf caseRows)]))

/-- A function node as a JavaScript function. -/
def nodeFunction (f : Flow) (n : Node) : M (List String) := do
  let tr ← match n.kind, n.transform with
    | .function, some tr => pure tr
    | _, _ => throw s!"the node {n.name} isn't a function"
  let c ← compiled s!"flow {f.name}, node {n.name}" (camel n.name ++ "Record") [("in", "input")] (nodeCtx n) (.union n.outW) tr
  let takes := callsAny [tr]
  pure (["/**", s!" * The function node {commentText n.name} of {commentText f.name}.",
    " * @param {" ++ (← jsType "$." "T." n.inTy) ++ "} input"]
    ++ (if takes then [" * @param {ReturnType<typeof standard>} provided what answers each provided interface the node calls"] else [])
    ++ [" * @returns {" ++ (← jsType "$." "T." (.union n.outW)) ++ "}", " */",
    s!"export function {nodeFn f n}(input{if takes then ", provided" else ""}) " ++ "{"] ++ indent [s!"return {c};"] ++ ["}"])

/-- A flow's module, without its header. `hasProvided` says whether the package has `provided.js`. -/
def flowModule (flows emitted : List Flow) (hasProvided : Bool) (f : Flow) : M String := do
  if (f.node? f.start).isNone then throw s!"flow {f.name}: the start node {f.start} doesn't exist"
  let mut functions : List (List String) := []
  let mut rows : List (String × List String) := []
  for n in f.nodes do
    if n.kind == .function then functions := functions ++ [← nodeFunction f n]
    rows := rows ++ [(n.name, ← nodeObject flows f n)]
  let subs := subsOf flows f
  let supplied := f.nodes.filter isSupplied
  let imports := ["import * as codec from \"./codec.js\";"]
    ++ (if hasProvided then ["import { standard } from \"./provided.js\";"] else [])
    ++ ["import * as $ from \"./runtime.js\";", "import * as T from \"./types.js\";"]
    ++ subs.map (fun g => s!"import * as sub_{subKey flows f g.name} from \"./{flowStem emitted g}.js\";")
    ++ supplied.map (fun n => "import { " ++ s!"{nodeFn f n} as body_{nodeKey flows f n}" ++ " } from \"./" ++ ((bodyPath emitted f n).drop 4).toString ++ "\";")
  let bodies := if supplied.isEmpty && subs.isEmpty then ["bodies: () => ({})"]
    else ["bodies: () => ({"] ++ indent (supplied.map (fun n => s!"{nodeKey flows f n}: body_{nodeKey flows f n},")
      ++ subs.map (fun g => s!"{subKey flows f g.name}: sub_{subKey flows f g.name}.flow.bodies(),")) ++ ["})"]
  let bounds := (f.edges.filter (·.bound.isSome)).map (fun e => (e.name, [toString (e.bound.getD 0)]))
  let table := ["/** The graph of " ++ commentText f.name ++ ": each node, its cases, and the edges that leave on each. */", "export const flow = {"]
    ++ indent ([s!"name: {jsString f.name},", s!"start: {jsString f.start},"]
      ++ (member "bounds" (mapOf bounds)).reverse.zipIdx.reverse.map (fun (l, i) => if i == 0 then l ++ "," else l)
      ++ [s!"standard: {if hasProvided then "standard" else "() => ({})"},"]
      ++ bodies.reverse.zipIdx.reverse.map (fun (l, i) => if i == 0 then l ++ "," else l)
      ++ (member "nodes" (mapOf rows)).reverse.zipIdx.reverse.map (fun (l, i) => if i == 0 then l ++ "," else l))
    ++ ["};"]
  let startTy ← match f.node? f.start with
    | some n => jsType "$." "T." n.inTy
    | none => pure "unknown"
  let run := ["/**", s!" * Runs {commentText f.name} from its start, {commentText f.start}, until the run rests, and gives how it rests.",
    " * `given.supplied` answers for each effect and relation node, and without it the body files do. `given.provided`",
    " * answers each provided interface, and without it the package's own answers do, where it has them.",
    " * @param {" ++ startTy ++ "} input", " * @param {{ supplied?: object, provided?: object }} [given]", " * @returns {Promise<$.Rest>}", " */",
    "export function run(input, given = {}) {", "  return $.run(flow, input, given);", "}"]
  pure ("\n".intercalate (imports ++ [""] ++ ((functions ++ [table, run]).map (fun b => "\n".intercalate b)).intersperse "") ++ "\n")

end Emit.Js
