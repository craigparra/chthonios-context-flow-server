import Emit.Py.Package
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
      (Py.package file flows flowName b verdict).map (·.map (fun f => { path := f.path, content := f.content, once := f.once })) }]

/-- The emitter of the binding's language. -/
def emitterOf (b : Binding) : Option Emitter := emitters.find? (·.language == b.profile.language.term)

/-- Whether a path of the binding's package is of a file made once. -/
def onceOf (b : Binding) (path : String) : Bool := ((emitterOf b).map (·.once path)).getD false

/-- Every file of the package for `flowName`, written by the emitter of the binding's language. -/
def package (file : Json) (flows : List Flow) (flowName : String) (b : Binding) (verdict : String) :
    Except String (List File) :=
  match emitterOf b with
  | some e => e.package file flows flowName b verdict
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
