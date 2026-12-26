import Flow.Ops
import Emit.Js.Types
/-!
The operations in JavaScript. Each is a function of `runtime.js`, chosen by the operation and the types of its
arguments, so that the code calls one function wherever Lean has one meaning.
-/
namespace Emit.Js
open Flow

/-- What an operation is in JavaScript. -/
inductive JsOp where
  /-- A function of `runtime.js`, on the arguments. -/
  | fn (name : String)
  /-- A function of `runtime.js` that makes records: it is given the record's class first. -/
  | classed (of : Ty) (name : String)

/-- The JavaScript for `op` on arguments of the types `ts`, or `none` when there is none. -/
def Op.js (op : Op) (ts : List Ty) : Option JsOp :=
  match op, ts with
  | .default, [_, d] => some (.fn (if nullable d then "orElseSome" else "orElse"))
  | .size, [.text] => some (.fn "sizeText")
  | .split, _ => some (.fn "split")
  | .join, _ => some (.fn "join")
  | _, _ => none

end Emit.Js
