import Emit.Direction
/-!
A language, as the binding's reader needs it: its vocabulary's determined directions, what its library answers, the
directions a profile takes when it names none, and its rule for a package's name. It holds no text in the language.

A language registers in two places. `Emit/Vocabularies.lean` lists this, and `Emit/Languages.lean` lists what writes
its packages.
-/
namespace Emit

/-- The directions a profile takes for the slots it doesn't fill. -/
structure Standard where
  naming : Term
  layout : Term
  tests : Term
  deriving Repr, BEq

structure Vocabulary where
  /-- Its language direction, such as `flow-bind-py:python-3-12`. -/
  language : String
  /-- Its vocabulary, such as `flow-bind-py`. -/
  group : String
  /-- The language as an emit's record words it, such as `python`. -/
  word : String
  /-- Its determined directions. The vocabulary in `chthonios-context` names the same ones. -/
  rows : List Row
  /-- The provided interfaces its library answers. -/
  libraryAnswers : List String := []
  /-- What an interface takes when a profile doesn't list it. -/
  standardAnswer : String → Term := fun _ => suppliedTerm
  /-- Why a direction of this vocabulary can't answer an interface, or none. -/
  refusesAnswer : String → Term → Option String := fun _ _ => none
  /-- None until the language has an emitter. -/
  standard : Option Standard := none
  /-- Why a package may not have this name, or none. -/
  refusesPackage : String → Option String := fun _ => none
  /-- A package's name for a flow file's, when no binding gives one. -/
  packageFor : String → String := id

end Emit
