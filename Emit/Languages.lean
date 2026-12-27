import Emit.Boundary
import Emit.Graph
import Emit.Examples
import Emit.Write
import Emit.Py.Package
import Emit.Java.Package
import Emit.Js.Package
import Emit.Rs.Package
import Emit.File
/-!
What writes a package in each language. This is the second of the two places a language registers: it adds its own
line to `emitters`, and nothing else here. `Emit/Vocabularies.lean` is the first.
-/
namespace Emit
open Flow
open Lean (Json)

/-- A language's generator: every file of the package for a flow, in order of path, with the manifest. It is given
the flow file, its flows, the flow's name, the binding and what the check found, `sound` or `open`. -/
structure Emitter where
  /-- Its language direction, as its vocabulary has it. -/
  language : String
  /-- Whether a path of its packages is of a file made once: a body, which is the reader's to write. -/
  once : String → Bool
  package : Json → List Flow → String → Binding → String → Except String (List File)

def emitters : List Emitter := [
  { language := Py.vocabulary.language, once := Py.isBody,
    package := fun file flows flowName b verdict =>
      (Py.package file flows flowName b verdict).map (·.map (fun f => { path := f.path, content := f.content, once := f.once })) },
  { language := Js.vocabulary.language, once := Js.isBody, package := Js.package },
  { language := Java.vocabulary.language, once := Java.isBody, package := Java.package },
  { language := Rs.vocabulary.language, once := Rs.isBody, package := Rs.package }]

/-- The emitter of the binding's language. -/
def emitterOf (b : Binding) : Option Emitter := emitters.find? (·.language == b.profile.language.term)

/-- Whether a path of the binding's package is of a file made once. -/
def onceOf (b : Binding) (path : String) : Bool := ((emitterOf b).map (·.once path)).getD false

/-- What a package is held to, whatever its language: the manifest is there and lists exactly the other files, each
with whether it is made once; every path stays inside the folder; none comes twice; and they are in order of path.
`flow emit`'s writer, the toolkit's and the emit record all read the manifest. -/
def checkPackage (files : List File) : Except String Unit := do
  for f in files do
    if !safePath f.path then throw s!"the package: {f.path} is no path inside the package's folder"
  for ((x : File), (y : File)) in files.zip (files.drop 1) do
    if x.path == y.path then
      throw s!"two files of the package would both be {x.path}: rename the flow or the node that gives it its name"
    if !(x.path < y.path) then throw s!"the package: its files aren't in order of path at {y.path}"
  let manifest ← match files.find? (·.path == "flow-manifest.json") with
    | some m => pure m
    | none => throw "the package has no flow-manifest.json"
  let listed : List (String × Bool) := match Json.parse manifest.content with
    | .ok j => ((j.getObjValAs? (Array Json) "files").toOption.getD #[]).toList.filterMap (fun (f : Json) =>
        (f.getObjValAs? String "path").toOption.map (fun p => (p, (f.getObjValAs? Bool "once").toOption.getD false)))
    | .error _ => []
  let others := files.filter (·.path != "flow-manifest.json")
  for f in others do
    match listed.find? (·.1 == f.path) with
    | none => throw s!"the package: flow-manifest.json doesn't list {f.path}"
    | some (_, once) =>
      if once != f.once then
        throw s!"the package: flow-manifest.json doesn't say whether {f.path} is made once, as the file does"
  for (p, _) in listed do
    if !others.any (·.path == p) then throw s!"the package: flow-manifest.json lists {p}, which the package doesn't have"

/-- Every file of the package for `flowName`, written by `e`. What no language may let through is refused before `e`
is asked, and what it gives is held to `checkPackage`. -/
def packageWith (e : Emitter) (file : Json) (flows : List Flow) (flowName : String) (b : Binding) (verdict : String) :
    Except String (List File) := do
  let top ← match findFlow flows flowName.toLower with
    | some f => pure f
    | none => throw s!"no flow {flowName}"
  -- A binding is of one flow.
  if let some bound := b.flow then
    if bound.toLower != top.name.toLower then
      throw s!"the binding {b.name} binds the flow {bound.toLower}, not {top.name}"
  let emitted := flowsFor flows top
  -- A flow's name and a node's are parts of a path.
  let plain := fun (s : String) => !s.isEmpty && !s.startsWith "." && s.toList.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.')
  for f in emitted do
    if !plain f.name then throw s!"the flow {f.name} has a name that can't be part of a file's path"
    for n in f.nodes do
      if !plain n.name then throw s!"flow {f.name}: the node {n.name} has a name that can't be part of a file's path"
  -- A body's directions are for a node the generator can't write.
  for (key, _) in b.bodies do
    let (flow, node) := match key.toLower.splitOn "/" with
      | [flow, node] => (flow, node)
      | _ => (top.name.toLower, key.toLower)
    let writable := emitted.flatMap (fun f => (f.nodes.filter isSupplied).map (fun n =>
      if f.name == top.name then n.name else s!"{f.name}/{n.name}"))
    match (emitted.find? (·.name.toLower == flow)).bind (fun f => f.nodes.find? (·.name.toLower == node)) with
    | none => throw s!"the binding: bodies: there is no node {key}. The nodes to write are {", ".intercalate writable}"
    | some n =>
      if !isSupplied n then
        throw (s!"the binding: bodies: {key} is a {match n.kind with
          | .function => "function"
          | .handoff => "handoff"
          | .flow => "flow"
          | .relation => "relation"
          | .effect => "effect"} node, which has no body to write. " ++ s!"The nodes to write are {", ".intercalate writable}")
  -- A body's examples are of its node's types, and ask for nothing its contract refuses.
  checkExamples emitted top b
  let files ← e.package file flows flowName b verdict
  checkPackage files
  -- A package says how it is tested, and carries each judged node's examples as they are here.
  let manifest := ((files.find? (·.path == "flow-manifest.json")).bind (fun m => (Json.parse m.content).toOption)).getD .null
  if b.vocabulary.testing.image.isEmpty || ((manifest.getObjVal? "tests").toOption.map (·.compress)) != some (testsJson emitted top b).compress then
    throw s!"the package: flow-manifest.json doesn't say how the package is tested, as {b.vocabulary.word}'s vocabulary gives it"
  for x in ← examplesFiles (digestOf file) emitted top b do
    match files.find? (·.path == x.path) with
    | none => throw s!"the package: it has no {x.path}, the examples the binding names, so {b.vocabulary.word} can't judge a body by them yet"
    | some had => if had.content != x.content then throw s!"the package: {x.path} isn't the examples the binding names"
  pure files

/-- Every file of the package for `flowName`, written by the emitter of the binding's language. -/
def package (file : Json) (flows : List Flow) (flowName : String) (b : Binding) (verdict : String) :
    Except String (List File) :=
  match emitterOf b with
  | some e => packageWith e file flows flowName b verdict
  | none => throw s!"the binding: flow emit has no emitter for {b.profile.language.term} yet"

/-- What `flow emit` prints, and the `emit` verb replies: each file's path and content, the graph's digest, the
digest of the output, which is the SHA-256 of the manifest that lists every file's, the verdict and the generator's
version. -/
def reply (file : Json) (flowName : String) (b : Binding) (verdict : String) (files : List File) : Json :=
  let manifest := ((files.find? (·.path == "flow-manifest.json")).map (·.content)).getD ""
  Json.mkObj [("files", .arr (files.map (fun f => Json.mkObj ([("path", .str f.path), ("content", .str f.content)]
    ++ (if f.once then [("once", .bool true)] else [])))).toArray),
    ("digest", .str (digestOf file)), ("output", .str (sha256Text manifest)), ("verdict", .str verdict),
    ("generator", .str version), ("flow", .str flowName.toLower), ("binding", b.words),
    ("bindingDigest", .str b.digest)]

end Emit
