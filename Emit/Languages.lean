import Emit.Package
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
  package : Json → List Flow → String → Binding → String → Except String (List File)

def emitters : List Emitter := [
  ⟨"flow-bind-py:python-3-12", pyPackage⟩]

/-- Every file of the package for `flowName`, written by the emitter of the binding's language. -/
def package (file : Json) (flows : List Flow) (flowName : String) (b : Binding) (verdict : String) :
    Except String (List File) :=
  match emitters.find? (·.language == b.profile.language.term) with
  | some e => e.package file flows flowName b verdict
  | none => throw s!"the binding: flow emit has no emitter for {b.profile.language.term} yet"

end Emit
