import Lean.ToExpr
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

/-- What a proof may assume of a provided interface: its contract, with its signature. -/
structure Contract where
  name : String
  params : Fields
  res : Ty
  ens : Expr
  deriving Repr, DecidableEq, Lean.ToExpr

def Provided.contract? (d : Provided) : Option Contract :=
  d.ensures.map (fun e => { name := d.name, params := d.params, res := d.res, ens := e })

mutual
/-- The provided interfaces the expression calls, by name. -/
def Expr.calls : Expr → List String
  | .lit _ | .scalar _ _ | .var _ => []
  | .field e _ => e.calls
  | .record efs => efs.calls
  | .tag _ p => p.calls
  | .ite c t e => c.calls ++ t.calls ++ e.calls
  | .matchOn e arms => e.calls ++ arms.calls
  | .letIn _ e body => e.calls ++ body.calls
  | .bin _ l r => l.calls ++ r.calls
  | .not e => e.calls
  | .listOp _ xs _ body => xs.calls ++ body.calls
  | .length xs => xs.calls
  | .fold xs init _ _ body => xs.calls ++ init.calls ++ body.calls
  | .listLit es => es.calls
  | .call _ args => args.calls
  | .provided name _ _ args => name :: args.calls
def EFields.calls : EFields → List String
  | .nil => []
  | .cons _ e rest => e.calls ++ rest.calls
def Exprs.calls : Exprs → List String
  | .nil => []
  | .cons e rest => e.calls ++ rest.calls
def Arms.calls : Arms → List String
  | .nil => []
  | .cons _ _ body rest => body.calls ++ rest.calls
end

/-- The world that answers what a table holds, and nothing else. A row is an interface's name and signature, the
arguments, and the answer. -/
def World.ofTable (table : List (String × Fields × Ty × List Value × Value)) : World :=
  fun name params res args =>
    table.findSome? (fun (n, ps, r, given, v) => if n = name ∧ ps = params ∧ r = res ∧ given = args then some v else Option.none)

end Flow
