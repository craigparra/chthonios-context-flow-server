import Flow.Syntax
/-!
The world: what each provided interface answers.

A provided interface is a function a flow uses and doesn't define. Evaluation takes the world as a parameter, so the
same world and the same arguments always give the same answer: that is what makes a provided interface pure. A
theorem about every world says nothing of what an interface answers, beyond what the world is assumed to keep.
-/
namespace Flow

/-- The interface's name, its parameters, its result type and the arguments, to the answer. `none` when the world
doesn't answer. The signature is part of the key, so one statement covers every signature. -/
abbrev World := String → Fields → Ty → List Value → Option Value

/-- The world that answers nothing. -/
def World.none : World := fun _ _ _ _ => Option.none

/-- A provided interface as a flow declares it: its name, its signature and, where one is stated, its contract, an
expression over the parameters by name and the result as `out`. `exact` marks one that gives the same bytes in every
language. -/
structure Provided where
  name : String
  params : Fields
  res : Ty
  ensures : Option Expr := Option.none
  ensuresText : String := ""
  exact : Bool := false
  deriving Repr, DecidableEq

end Flow
