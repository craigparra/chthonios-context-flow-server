import Flow.Scalar
import Emit.Java.Text
/-!
The Java for each scalar type.

Lean compares values by their structure: `Decimal "1.0"` isn't `Decimal "1.00"`, a NaN equals itself and `-0.0`
isn't `0.0`. Java's `BigDecimal.equals`, `Double.equals` and a record's `equals` say the same, so a decimal is a
`BigDecimal` and a float a `double`. A whole number of any size is a `BigInteger`. A date, a time and an instant are
`java.time`'s. A duration, bytes and a URI are classes of the package's runtime, each for a reason its class says.

Lean doesn't prove this text. The fixtures test it.
-/
namespace Emit.Java
open Flow

/-- A whole number as Java writes a `BigInteger`. -/
def intLiteral (i : Int) : String :=
  if i == 0 then "BigInteger.ZERO" else if i == 1 then "BigInteger.ONE" else if i == 2 then "BigInteger.TWO"
  else if i == 10 then "BigInteger.TEN"
  else if -9223372036854775808 ≤ i && i ≤ 9223372036854775807 then s!"BigInteger.valueOf({i}L)"
  else s!"new BigInteger({javaString (toString i)})"

structure ScalarRow where
  scalar : Scalar
  /-- The Java type, where a type's argument can stand: `Double`. -/
  type : String
  /-- The Java type of a record's component: `double`. -/
  component : String
  /-- The constant of the runtime's `Wire` that reads and writes it. -/
  wire : String
  /-- A literal: the Java for the text JSON holds for the value. -/
  literal : String → String

private def sizedRow (s : Scalar) : ScalarRow :=
  { scalar := s, type := "BigInteger", component := "BigInteger", wire := s!"Wire.{s.name.toUpper}",
    literal := fun t => intLiteral (t.toInt?.getD 0) }

private def floatLiteral (boxed parse : String) (suffix : String) (t : String) : String :=
  if t == "NaN" then s!"{boxed}.NaN" else if t == "Infinity" then s!"{boxed}.POSITIVE_INFINITY"
  else if t == "-Infinity" then s!"{boxed}.NEGATIVE_INFINITY" else if t == "-0.0" then s!"-0.0{suffix}"
  else s!"Scalars.{parse}({javaString t})"

/-- A row for each scalar type. `Tests/JavaEmit.lean` fails when one is missing. -/
def scalars : List ScalarRow :=
  [.int8, .int16, .int32, .int64, .uint8, .uint16, .uint32, .uint64].map sizedRow ++ [
  { scalar := .decimal, type := "BigDecimal", component := "BigDecimal", wire := "Wire.DECIMAL",
    literal := fun t => s!"new BigDecimal({javaString t})" },
  { scalar := .float32, type := "Float", component := "float", wire := "Wire.FLOAT32", literal := floatLiteral "Float" "float32" "f" },
  { scalar := .float64, type := "Double", component := "double", wire := "Wire.FLOAT64", literal := floatLiteral "Double" "float64" "" },
  { scalar := .bytes, type := "Bytes", component := "Bytes", wire := "Wire.BYTES", literal := fun t => s!"Bytes.ofHex({javaString t})" },
  { scalar := .date, type := "LocalDate", component := "LocalDate", wire := "Wire.DATE", literal := fun t => s!"Scalars.date({javaString t})" },
  { scalar := .time, type := "LocalTime", component := "LocalTime", wire := "Wire.TIME", literal := fun t => s!"Scalars.time({javaString t})" },
  { scalar := .instant, type := "Instant", component := "Instant", wire := "Wire.INSTANT",
    literal := fun t => s!"Scalars.instant({javaString t})" },
  { scalar := .duration, type := "Duration", component := "Duration", wire := "Wire.DURATION",
    literal := fun t => s!"Scalars.duration({javaString t})" },
  { scalar := .uuid, type := "UUID", component := "UUID", wire := "Wire.UUID", literal := fun t => s!"Scalars.uuid({javaString t})" },
  { scalar := .uri, type := "Uri", component := "Uri", wire := "Wire.URI", literal := fun t => s!"Scalars.uri({javaString t})" }]

def scalarRow? (s : Scalar) : Option ScalarRow := scalars.find? (·.scalar == s)

end Emit.Java
