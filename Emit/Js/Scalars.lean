import Flow.Scalar
import Flow.Json
import Flow.Bytes
import Emit.Js.Text
/-!
The scalar types in JavaScript: what holds a value of each, and the codec of `runtime.js` that reads and writes it.

A whole number of any size is a bigint. A float is a number, and JSON keeps its bits. Text is counted in code points.
The other types are classes of the runtime's own, so that none is hidden by a global or hides one.
-/
namespace Emit.Js
open Flow

structure ScalarRow where
  /-- The codec, a name of `runtime.js`. -/
  codec : String
  /-- What holds a value, for a reader. -/
  holds : String

/-- A row for each scalar type. A test holds this to `Scalar.all`. -/
def scalarTable : List (Scalar × ScalarRow) := [
  (.int8, ⟨"int8Codec", "bigint"⟩), (.int16, ⟨"int16Codec", "bigint"⟩), (.int32, ⟨"int32Codec", "bigint"⟩),
  (.int64, ⟨"int64Codec", "bigint"⟩), (.uint8, ⟨"uint8Codec", "bigint"⟩), (.uint16, ⟨"uint16Codec", "bigint"⟩),
  (.uint32, ⟨"uint32Codec", "bigint"⟩), (.uint64, ⟨"uint64Codec", "bigint"⟩),
  (.decimal, ⟨"decimalCodec", "$.Decimal"⟩), (.float32, ⟨"float32Codec", "number"⟩), (.float64, ⟨"float64Codec", "number"⟩),
  (.bytes, ⟨"bytesCodec", "Uint8Array"⟩), (.date, ⟨"dateCodec", "$.PlainDate"⟩), (.time, ⟨"timeCodec", "$.PlainTime"⟩),
  (.instant, ⟨"instantCodec", "$.Instant"⟩), (.duration, ⟨"durationCodec", "$.Duration"⟩),
  (.uuid, ⟨"uuidCodec", "string"⟩), (.uri, ⟨"uriCodec", "string"⟩)]

/-- The codec of a scalar type: a name of `runtime.js`. -/
def scalarCodec (s : Scalar) : Option String := (scalarTable.lookup s).map (·.codec)

/-- A whole number. -/
def intLit (i : Int) : String := if i < 0 then s!"(-{i.natAbs}n)" else s!"{i}n"

/-- A literal of a scalar type. A sized integer is its number and an identifier its text. Any other is made from the
text JSON holds for it. -/
def scalarLiteral (s : Scalar) (v : Value) : Option String :=
  let text := match s.toJson v with
    | Lean.Json.str t => t
    | j => j.compress
  match s, v with
  | .bytes, .bytes bs => some s!"$.bytesOf({jsString (Bytes.toHex bs)})"
  | .uuid, .text t | .uri, .text t => some (jsString t)
  | .decimal, _ => some s!"$.Decimal.of({jsString text})"
  | .date, _ => some s!"$.PlainDate.of({jsString text})"
  | .time, _ => some s!"$.PlainTime.of({jsString text})"
  | .instant, _ => some s!"$.Instant.of({jsString text})"
  | .duration, _ => some s!"$.Duration.of({jsString text})"
  | .float32, _ => some s!"$.float32Of({jsString text})"
  | .float64, _ => some s!"$.float64Of({jsString text})"
  | _, .int i => if s.sized then some (intLit i) else none
  | _, _ => none

end Emit.Js
