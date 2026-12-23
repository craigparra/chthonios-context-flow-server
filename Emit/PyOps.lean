import Flow.Ops
import Emit.Py
/-!
The Python for each built-in operation.

Lean doesn't prove this text. The fixtures test it: every expected value in them is what Lean's evaluator gave. An
operation is here only once some emitted package's fixtures exercise it.
-/
namespace Emit
open Flow

/-- Python text with how tightly its outermost operator binds, so that the text around it knows when to add
parentheses. `stmts` run first. -/
structure Code where
  stmts : List String := []
  expr : String
  prec : Nat := 15

/-- The text, in parentheses when it binds less tightly than `min`. -/
def Code.at (c : Code) (min : Nat) : String := if c.prec < min then "(" ++ c.expr ++ ")" else c.expr

/-- Whether the text can be written twice without doing work twice: a name, or a field of one. -/
def Code.plain (c : Code) : Bool := c.prec == 15 && c.expr.toList.all (fun ch => ch.isAlphanum || ch == '_' || ch == '.')

inductive PyOp where
  /-- Written where it is used. -/
  | inline (render : List Code → Code)
  /-- A function of `_runtime.py`: its name and its source. -/
  | runtime (name : String) (source : List String)

def pyDefault : List String :=
  ["def default(value, otherwise):",
   "    \"\"\"The value, or `otherwise` when there is none.\"\"\"",
   "    return otherwise if value is None else value"]

def pySplit : List String :=
  ["def split(text: str, delimiter: str) -> list[str]:",
   "    \"\"\"The pieces between each delimiter, empty ones too. An empty delimiter gives the text whole.\"\"\"",
   "    return [text] if delimiter == \"\" else text.split(delimiter)"]

/-- Every function `_runtime.py` may hold, so that no name from a flow takes one's place. -/
def runtimeNames : List String := ["default", "split"]

/-- The Python for `op` on arguments of the types `ts`, or `none` when there is none yet. -/
def Op.python (op : Op) (ts : List Ty) (args : List Code) : Option PyOp :=
  match op, ts with
  | .default, _ =>
    match args with
    | [o, _] =>
      if o.plain then some (.inline (fun
        | [o, d] => { expr := s!"{o.expr} if {o.expr} is not None else {d.at 1}", prec := 1 }
        | _ => { expr := "" }))
      else some (.runtime "default" pyDefault)
    | _ => none
  | .size, [.text] => some (.inline (fun
      | [s] => { expr := s!"len({s.expr})" }
      | _ => { expr := "" }))
  | .split, _ => some (.runtime "split" pySplit)
  | _, _ => none

end Emit
