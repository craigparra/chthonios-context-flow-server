import Emit.Answers
import Emit.Binding
import Emit.Graph
import Emit.Fixtures
import Emit.File
/-!
What a node's body must do, held to the node: the examples a binding names for a node are of the node's types, and
an output they ask for keeps the node's contract. A package is not written from examples that don't.
-/
namespace Emit
open Flow
open Lean (Json)

private def kindWord (n : Node) : String :=
  match n.kind with
  | .function => "function"
  | .handoff => "handoff"
  | .flow => "flow"
  | .relation => "relation"
  | .effect => "effect"

/-- An example as Lean reads it: the input, and the output, `none` where the body must give no answer. -/
structure ReadExample where
  name : String
  input : Value
  out : Option Value
  shown : Bool

/-- The flow and the node a key of `judgedBy` names: a node of the bound flow, or `<flow>/<node>`. -/
def exampleNode (emitted : List Flow) (top : Flow) (key : String) : Except String (Flow × Node) := do
  let (flow, node) := match key.toLower.splitOn "/" with
    | [flow, node] => (flow, node)
    | _ => (top.name.toLower, key.toLower)
  let writable := emitted.flatMap (fun f => (f.nodes.filter isSupplied).map (fun n =>
    if f.name == top.name then n.name else s!"{f.name}/{n.name}"))
  match (emitted.find? (·.name.toLower == flow)).bind (fun f => (f.nodes.find? (·.name.toLower == node)).map (fun n => (f, n))) with
  | none => throw s!"the binding: judgedBy: there is no node {key}. The nodes with a body are {", ".intercalate writable}"
  | some (f, n) =>
    if !isSupplied n then
      throw s!"the binding: judgedBy: {key} is a {kindWord n} node, which has no body to judge. The nodes with a body are {", ".intercalate writable}"
    pure (f, n)

/-- Where a JSON holds a field its type hasn't, as a path. A flow reads past one, and an example mustn't: an optional
field misspelt would ask for its absence. What a `Json` holds is its own. -/
partial def unknownFields (t : Ty) (j : Json) : List String :=
  let under := fun (name : String) (found : List String) => found.map (fun p => s!"{name}.{p}")
  let fields := fun (known : List (String × Ty)) (kvs : List (String × Json)) => kvs.flatMap (fun (n, x) =>
    match known.lookup n with
    | some ft => under n (unknownFields ft x)
    | none => [n])
  match t, j with
  | .list et, .arr js | .set et, .arr js => js.toList.zipIdx.flatMap (fun (x, i) => under (toString i) (unknownFields et x))
  | .map k v, .arr js => js.toList.zipIdx.flatMap (fun (x, i) => match x with
    | .obj kvs => under (toString i) (fields [("key", k), ("value", v)] kvs.toList)
    | _ => [])
  | .map _ v, .obj kvs => kvs.toList.flatMap (fun (n, x) => under n (unknownFields v x))
  | .record fs, .obj kvs => fields fs.toList kvs.toList
  | .union cs, j => match Ty.optOf? (.union cs), j with
    | some _, .null => []
    | some inner, j => unknownFields inner j
    | none, .obj kvs =>
      let payload := match cs.find? ((j.getObjValAs? String "tag").toOption.getD "") with
        | some (.record .nil) | none => []
        | some ct => [("value", ct)]
      fields (("tag", .text) :: payload) kvs.toList
    | none, _ => []
  | _, _ => []

/-- The examples of one node, read as the node's types. An output's contract is judged where Lean can: an `ensures`
that calls an interface has no answer here, and the package's examples check holds the output to it. -/
def readExamplesOf (f : Flow) (n : Node) (key : String) (e : Examples) : Except String (List ReadExample) := do
  let what := s!"the examples {e.name}"
  if e.flow.toLower != f.name.toLower || e.node.toLower != n.name.toLower then
    throw s!"{what} are for {e.node.toLower} of {e.flow.toLower}, and the binding names them at {key.toLower}, which is {n.name} of {f.name}"
  if e.examples.isEmpty then throw s!"{what} have no example. Give at least one input with the output the body must give"
  let read ← e.examples.mapM (fun x => do
    let known := fun (part : String) (t : Ty) (j : Json) => match unknownFields t j with
      | [] => pure ()
      | found => (throw s!"{what}: the example {x.name}: its {part} has {", ".intercalate found}, which {n.name}'s type hasn't" : Except String Unit)
    let input ← match Value.fromJson n.inTy x.input with
      | .ok v => pure v
      | .error why => throw s!"{what}: the example {x.name}: its in isn't an input of {n.name}: {why}"
    known "in" n.inTy x.input
    let out ← match x.out with
      | .null => pure none
      | j => match Value.fromJson (.union n.outW) j with
        | .ok v => pure (some v)
        | .error why => throw s!"{what}: the example {x.name}: its out isn't an output of {n.name}: {why}"
    if x.out != .null then known "out" (.union n.outW) x.out
    if let some o := out then
      if !callsAny n.ensures.toList && !ensuresHolds World.none n input o then
        throw s!"{what}: the example {x.name}: its out breaks what {n.name} ensures, so no body may give it"
    pure ({ name := x.name, input, out, shown := x.shown } : ReadExample))
  for x in read do
    if let some y := read.find? (fun y => y.name != x.name && y.input == x.input) then
      throw s!"{what}: the examples {x.name} and {y.name} have the same input. A body gives one output for an input"
  pure read

/-- Each judged node with its examples as read, in the binding's order. -/
def judgedNodes (emitted : List Flow) (top : Flow) (b : Binding) : Except String (List (Flow × Node × Examples × List ReadExample)) :=
  b.examples.mapM (fun (key, e) => do
    let (f, n) ← exampleNode emitted top key
    pure (f, n, e, ← readExamplesOf f n key e))

/-- Every node's examples, held to its node. -/
def checkExamples (emitted : List Flow) (top : Flow) (b : Binding) : Except String Unit := do
  let _ ← judgedNodes emitted top b

/-- The examples of one node as a package carries them: what a judge gives the node's body, and what it must get. -/
def examplesFixture (digest : String) (f : Flow) (n : Node) (xs : List ReadExample) : Json :=
  (Json.mkObj [("flow", .str f.name), ("node", .str n.name), ("examples", .arr (xs.map (fun x =>
    Json.mkObj [("name", .str x.name), ("in", x.input.toJson n.inTy), ("out", (x.out.map (·.toJson (.union n.outW))).getD .null),
      ("shown", .bool x.shown)])).toArray)]).setObjVal! "generated" (generatedJson digest)

/-- Where a package of the binding's language holds a node's examples. -/
def examplesPath (b : Binding) (f : Flow) (n : Node) : String :=
  s!"{b.vocabulary.testing.fixtures}/examples/{f.name}/{n.name}.json"

/-- The examples fixture of each judged node, which every language's package holds as it is here. -/
def examplesFiles (digest : String) (emitted : List Flow) (top : Flow) (b : Binding) : Except String (List File) := do
  pure ((← judgedNodes emitted top b).map (fun (f, n, _, xs) => ({ path := examplesPath b f n, content := (examplesFixture digest f n xs).pretty ++ "\n" } : File)))

/-- The binding as a package's manifest holds it. A hidden example is named there, and its values are in the examples
fixture alone, so that a package without that file is what a body's writer may see. -/
def boundJson (b : Binding) : Json :=
  if b.examples.isEmpty then b.toJson else
  b.toJson.setObjVal! "judgedBy" (Json.mkObj (b.examples.map (fun (k, e) =>
    (k.toLower, e.toJson.setObjVal! "cases" (.arr (e.examples.map (fun x =>
      if x.shown then Json.mkObj [("name", .str x.name), ("in", x.input), ("out", x.out), ("shown", .bool true)]
      else Json.mkObj [("name", .str x.name), ("shown", .bool false)])).toArray)))))

/-- How the package is tested, as its manifest says it: the image, the command of the generated tests, and with
examples, their command, the survivors each node's allow, and the mutation command of the profile's direction. -/
def testsJson (emitted : List Flow) (top : Flow) (b : Binding) : Json :=
  let t := b.vocabulary.testing
  let judged := (judgedNodes emitted top b).toOption.getD []
  let allowed := judged.filterMap (fun (f, n, e, _) => e.survivors.map (fun k => (s!"{f.name}/{n.name}", Json.num k)))
  let mutation := b.profile.mutation.bind (fun m => t.mutation.lookup m.term)
  Json.mkObj ([("image", .str t.image), ("tests", .arr (t.tests.map Json.str).toArray)]
    ++ (if t.install.isEmpty then [] else [("install", Json.arr (t.install.map Json.str).toArray)])
    ++ (if judged.isEmpty then [] else
      [("examples", Json.arr (t.examples.map Json.str).toArray)]
      ++ (if allowed.isEmpty then [] else [("survivors", Json.mkObj allowed)])
      ++ (mutation.map (fun m => [("mutation", Json.arr (m.map Json.str).toArray)])).getD []))

/-- What whoever writes a node's body is told beside its stub: the generated files that define its types, what it
ensures as the flow says it, and the flow's own examples. No example a binding names is here. -/
def briefJson (n : Node) (reads : List String) : Json :=
  Json.mkObj ([("reads", .arr (reads.map Json.str).toArray)]
    ++ (if n.ensuresText.isEmpty then [] else [("ensures", .str n.ensuresText)])
    ++ [("examples", .arr (n.examples.map (fun (i, o) =>
      Json.mkObj [("in", i.toJson n.inTy), ("out", o.toJson (.union n.outW))])).toArray)])

end Emit
