import Emit.Js.Text
/-!
The provided interfaces in JavaScript: the name of each one's method, and the answer the runtime has for each of the
standard set that it can answer with what every JavaScript has.

Lean doesn't know what an interface answers, so no fixture tests an answer. `test/provided.test.js` holds each to its
interface's type and contract, and `hash.sha256` to digests Lean computes.
-/
namespace Emit.Js

/-- The method of the provided for an interface: `hash.sha256` is `hashSha256`. -/
def providedFn (name : String) : String := safe (lowerCamel name)

/-- The runtime's answer for a provided interface: a function of `runtime.js` that takes the interface's arguments,
after the class of the interface's result where `classed` says the function makes one, and what it is made from. -/
structure Default where
  fn : String
  classed : Bool := false
  uses : String

/-- The runtime's answer for a standard interface, or none. -/
def standardDefault (name : String) : Option Default :=
  match name with
  | "regex.matches" => some { fn := "regexMatches", uses := "RegExp" }
  | "regex.replace" => some { fn := "regexReplace", uses := "RegExp" }
  | _ => none

end Emit.Js
