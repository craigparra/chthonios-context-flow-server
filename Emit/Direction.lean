/-!
A direction: a term of the vocabulary `flow-bind` or of a language's, such as `flow-bind-py`.

A determined direction is a row, and the generator follows it. An instructed one is prose for whoever writes what the
generator can't, and decides no byte of the code.
-/
namespace Emit

/-- A direction, as the exported binding gives it. `comment` is the instruction. -/
structure Term where
  term : String
  slot : String
  mode : String := "determined"
  label : String := ""
  comment : String := ""
  interface : Option String := none
  deriving Repr, BEq

/-- A determined direction the generator follows: its term, its slot, and the one interface it answers. -/
structure Row where
  term : String
  slot : String
  interface : Option String := none
  deriving Repr, BEq

/-- A determined direction, by its term and slot. -/
def determined (term slot : String) (interface : Option String := none) : Term := { term, slot, interface }

/-- The core's determined directions, which every language takes. -/
def coreRows : List Row := [⟨"flow-bind:library", "component", none⟩]

/-- The core's direction for an interface the package doesn't answer, with the vocabulary's own words. -/
def suppliedTerm : Term :=
  { term := "flow-bind:supplied", slot := "provides", mode := "instructed", label := "supplied",
    comment := "The package gives no answer of its own for this interface. Whoever uses or completes the package "
      ++ "supplies one, and the package's tests hold it to the interface's contract." }

end Emit
