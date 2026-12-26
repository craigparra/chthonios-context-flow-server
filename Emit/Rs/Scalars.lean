import Flow.Scalar
import Emit.Rs.Text
/-! Each scalar type of the flow language as Rust: its type, and a literal of it. -/
namespace Emit.Rs
open Flow

/-- Each scalar type, with the type that holds it. A sized integer is Rust's own. Every other is the runtime's. -/
def scalarRows : List (Scalar × String) :=
  [(.int8, "i8"), (.int16, "i16"), (.int32, "i32"), (.int64, "i64"),
   (.uint8, "u8"), (.uint16, "u16"), (.uint32, "u32"), (.uint64, "u64"),
   (.decimal, "rt::Decimal"), (.float32, "rt::Float32"), (.float64, "rt::Float64"), (.bytes, "rt::Bytes"),
   (.date, "rt::Date"), (.time, "rt::Time"), (.instant, "rt::Instant"), (.duration, "rt::Duration"),
   (.uuid, "rt::Uuid"), (.uri, "rt::Uri")]

def scalarType (s : Scalar) : String := (scalarRows.lookup s).getD "rt::Unit"

/-- Whether a value of the type is copied, not cloned. -/
def scalarCopies (s : Scalar) : Bool := s.sized

/-- A whole number as a `BigInt`. -/
def intLiteral (i : Int) : String :=
  if -9223372036854775808 ≤ i && i ≤ 9223372036854775807 then s!"rt::int({i})"
  else if i < 0 then s!"(-rt::big({rsString (toString (-i))}))"
  else s!"rt::big({rsString (toString i)})"

/-- A literal of a scalar type, from the value Lean holds for it. -/
def scalarLiteral (s : Scalar) (v : Value) : Option String :=
  match s, v with
  | .decimal, .decimal u scale => some s!"rt::Decimal::new({intLiteral u}, {scale})"
  | .float32, .float _ b => some s!"rt::Float32::from_bits({b})"
  | .float64, .float _ b => some s!"rt::Float64::from_bits({b})"
  | .bytes, .bytes bs => some (if bs.isEmpty then "rt::Bytes(Vec::new())" else s!"rt::Bytes(vec![{", ".intercalate (bs.map toString)}])")
  | .uuid, .text t => some s!"rt::Uuid::held({rsString t})"
  | .uri, .text t => some s!"rt::Uri::held({rsString t})"
  | .date, .int i => some s!"rt::Date::held({i})"
  | .time, .int i => some s!"rt::Time::held({i})"
  | .instant, .int i => some s!"rt::Instant::held({i})"
  | .duration, .int i => some s!"rt::Duration::of_nanos({intLiteral i})"
  | s, .int i => if s.sized then some (if i < 0 then s!"({i}_{scalarType s})" else s!"{i}_{scalarType s}") else none
  | _, _ => none

end Emit.Rs
