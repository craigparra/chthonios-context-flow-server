import Emit.Py.Vocabulary
import Emit.Java.Vocabulary
import Emit.Js.Vocabulary
/-!
The languages a binding may name, each by its vocabulary. This is the first of the two places a language registers:
it adds its own line to `vocabularies`, and nothing else here.

A language with no `standard` has no emitter yet. A binding that names it is read, and refused by name.
-/
namespace Emit

/-- A language that has only its name so far. -/
private def named (language group word : String) : Vocabulary :=
  { language, group, word, rows := [⟨language, "language", none⟩] }

def vocabularies : List Vocabulary := [
  Py.vocabulary,
  named "flow-bind-js:node-22" "flow-bind-js" "javascript",
  Java.vocabulary,
  Js.vocabulary,
  named "flow-bind-java:java-21" "flow-bind-java" "java",
  named "flow-bind-rs:rust-2021" "flow-bind-rs" "rust"]

/-- Every determined direction: the core's, then each language's. The vocabularies in `chthonios-context` name the same
ones, and `tools/test_directions.py` fails when they differ. -/
def rows : List Row := coreRows ++ vocabularies.flatMap (·.rows)

/-- The vocabulary of a language direction. -/
def vocabularyOf (language : String) : Option Vocabulary := vocabularies.find? (·.language == language)

/-- The language a flow is emitted in when no binding names one. -/
def fallback : Vocabulary := Py.vocabulary
def fallbackStandard : Standard := Py.standard

end Emit
