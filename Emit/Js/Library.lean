import Emit.Js.Text
/-!
The provided interfaces in JavaScript: the name of each one's method, and the answer the runtime has for each of the
standard set that it can answer with what every JavaScript has.

Lean doesn't know what an interface answers, so no fixture tests an answer. `test/provided.test.js` holds each to its
interface's type and contract, and `hash.sha256` to digests Lean computes.
-/
namespace Emit.Js

/-- The method of the provided for an interface: `hash.sha256` is `hashSha256`. -/
def providedFn (name : String) : String :=
  let c := lowerCamel name
  -- `value.of` would be `valueOf`, which every object has: a provided with that method changes what the object is.
  if memberNames.contains c || c.startsWith "__" then c ++ "_" else safe c

/-- The runtime's answer for a provided interface: a function of `runtime.js` that takes the interface's arguments,
after the class of the interface's result where `classed` says the function makes one, and what it is made from. -/
structure Default where
  fn : String
  classed : Bool := false
  /-- The function rounds: it is given the class of each way to round first. -/
  rounding : Bool := false
  uses : String

/-- The runtime's answer for a standard interface, or none: `locale.*` needs data the language doesn't promise.
`zone.to_instant` gives the earlier instant here, and the direction `later-instant` gives the later. -/
def standardDefault (name : String) : Option Default :=
  match name with
  | "regex.matches" => some { fn := "regexMatches", uses := "RegExp" }
  | "regex.replace" => some { fn := "regexReplace", uses := "RegExp" }
  | "float.add" => some { fn := "floatAdd", uses := "number" }
  | "float.sub" => some { fn := "floatSub", uses := "number" }
  | "float.mul" => some { fn := "floatMul", uses := "number" }
  | "float.div" => some { fn := "floatDiv", uses := "number" }
  | "float.sqrt" => some { fn := "floatSqrt", uses := "Math.sqrt" }
  | "float.of_decimal" => some { fn := "floatOfDecimal", uses := "bigint" }
  | "float.to_decimal" => some { fn := "floatToDecimal", rounding := true, uses := "bigint" }
  | "hash.sha256" => some { fn := "sha256", uses := "the runtime's own SHA-256" }
  | "zone.to_local" => some { fn := "zoneToLocal", classed := true, uses := "Intl.DateTimeFormat" }
  | "zone.to_instant" => some { fn := "zoneToInstantEarlier", uses := "Intl.DateTimeFormat" }
  | "compress.deflate" => some { fn := "deflate", uses := "the runtime's own DEFLATE" }
  | "compress.inflate" => some { fn := "inflate", uses := "the runtime's own DEFLATE" }
  | _ => none

end Emit.Js
