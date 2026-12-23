import Tests.Harness
import Tests.Eval
import Flow.Enumerate
open Tests Flow

/-! Each type of the language: how it is written, read from JSON and written back, tested and enumerated. -/
namespace Tests.Types
open Tests.Eval (tyOf evalOf ty)

/-- The type written as `src`, or an error. -/
def tyE (src : String) : Except String Ty := parseTy [] src

/-- Reads JSON text as a value of the type, and writes it back as compact JSON. -/
def round (t : String) (json : String) : Except String String := do
  let t ← tyE t
  let v ← (Lean.Json.parse json).bind (Value.fromJson t)
  if !hasType v t then throw s!"read a value that doesn't have the type: {repr v}"
  pure (v.toJson t).compress

def same (name t json : String) : IO Unit := expectEq name (round t json).toOption (some json)

def sized : IO Unit := do
  for n in ["Int8", "Int16", "Int32", "Int64", "UInt8", "UInt16", "UInt32", "UInt64"] do
    expectEq s!"{n} is a type, and is shown as it is written" ((tyE n).map Ty.show).toOption (some n)
  expectEq "a list of a sized integer" ((tyE "List UInt8?").map Ty.show).toOption (some "List (UInt8)?")
  same "Int8 at its greatest" "Int8" "127"
  same "Int8 at its least" "Int8" "-128"
  expectError "Int8 past its greatest is refused" (round "Int8" "128") ["Int8", "-128", "127", "128"]
  expectError "Int8 past its least is refused" (round "Int8" "-129") ["Int8"]
  expectError "UInt8 below zero is refused" (round "UInt8" "-1") ["UInt8", "0", "255"]
  same "UInt8 at its greatest" "UInt8" "255"
  same "Int64 at its least, which is text beyond 2^53" "Int64" "\"-9223372036854775808\""
  same "UInt64 at its greatest" "UInt64" "\"18446744073709551615\""
  expectEq "UInt64 at its greatest reads as a number too" (round "UInt64" "18446744073709551615").toOption
    (some "\"18446744073709551615\"")
  expectError "UInt64 past its greatest is refused" (round "UInt64" "18446744073709551616") ["UInt64"]
  same "2^53 is still a number" "Int64" "9007199254740992"
  same "one past 2^53 is text" "Int64" "\"9007199254740993\""
  expectError "a number within 2^53 isn't accepted as text" (round "Int32" "\"42\"") ["Int32", "as a number"]
  expectError "nor is text with a leading zero" (round "UInt64" "\"09007199254740993\"") ["UInt64"]
  expectError "an Int within 2^53 isn't accepted as text either" (round "Int" "\"42\"") ["Int", "as a number"]
  expectError "a sized integer isn't a fraction" (round "Int32" "1.5") ["Int32"]
  expectError "nor text that isn't a number" (round "Int32" "\"x\"") ["Int32"]
  expectError "nor text with a space" (round "Int32" "\" 1\"") ["Int32"]
  same "an Int beyond 2^53 is text too" "Int" "\"123456789012345678901234567890\""
  expectEq "and reads as a number" (round "Int" "123456789012345678901234567890").toOption
    (some "\"123456789012345678901234567890\"")
  same "an Int within it is a number, as before" "Int" "-42"
  check "300 isn't a UInt8" (!hasType (.int 300) (.scalar .uint8))
  check "255 is" (hasType (.int 255) (.scalar .uint8))
  check "text isn't a UInt8" (!hasType (.text "1") (.scalar .uint8))
  let (vs, cut) := enumerate (.scalar .int8) 3 10000
  check "the search tries the ends of Int8" ([-128, 0, 127].all (fun (i : Int) => vs.contains (.int i)) && !cut)
  check "and only values of Int8" (vs.all (fun v => hasType v (.scalar .int8)))
  let (us, _) := enumerate (.scalar .uint64) 3 10000
  check "the search tries the ends of UInt64" (us.contains (.int 0) && us.contains (.int 18446744073709551615))
  check "and nothing below zero" (us.all (fun v => hasType v (.scalar .uint64)))
  -- A type a flow defines keeps its name, even one that a later scalar has.
  expectEq "a flow's own type named Int8 wins"
    ((parseTypes "type Int8 = Text").bind (parseTy · "Int8")).toOption (some .text)

def decimal : IO Unit := do
  expectEq "Decimal is a type" ((tyE "Decimal").map Ty.show).toOption (some "Decimal")
  same "a decimal keeps its scale" "Decimal" "\"12.50\""
  same "a negative decimal" "Decimal" "\"-0.05\""
  same "a decimal with no fraction" "Decimal" "\"7\""
  same "zero with a scale" "Decimal" "\"0.00\""
  same "a decimal beyond any float" "Decimal" "\"123456789012345678901234567890.000000000000000000001\""
  for bad in ["-0.0", "-0", "+1", "1e3", ".5", "5.", "", "01", "1.2.3", " 1", "1,5", "--1", "0x1"] do
    expectError s!"the decimal text '{bad}' is refused" (round "Decimal" s!"\"{bad}\"") ["Decimal"]
  expectError "a decimal isn't a JSON number, which has no scale" (round "Decimal" "12.5") ["Decimal", "text"]
  expectEq "1250 at scale 2 is 12.50" ((Lean.Json.parse "\"12.50\"").bind (Value.fromJson (.scalar .decimal))).toOption
    (some (.decimal 1250 2))
  check "a decimal has the type" (hasType (.decimal 1250 2) (.scalar .decimal))
  check "a number hasn't" (!hasType (.int 1250) (.scalar .decimal))
  check "a decimal isn't an Int" (!hasType (.decimal 1 0) .int)
  let (vs, _) := enumerate (.scalar .decimal) 3 10000
  check "the search tries zero, a negative and a fraction"
    (vs.contains (.decimal 0 0) && vs.contains (.decimal (-1) 0) && vs.contains (.decimal 5 1))
  check "and only decimals" (vs.all (fun v => hasType v (.scalar .decimal)))
  expectEq "Rounding is a type the language defines" ((tyE "Rounding").map Ty.show).toOption
    (some "(| HalfEven | HalfUp | Down | Up | Floor | Ceiling)")

/-- The value read from JSON text as the type. -/
def read (t json : String) : Option Value :=
  ((tyE t).bind (fun t => (Lean.Json.parse json).bind (Value.fromJson t))).toOption

def floats : IO Unit := do
  for n in ["Float32", "Float64"] do
    expectEq s!"{n} is a type" ((tyE n).map Ty.show).toOption (some n)
  expectEq "1.5 as a double" (read "Float64" "1.5") (some (.float true 4609434218613702656))
  expectEq "1.5 as a single" (read "Float32" "1.5") (some (.float false 1069547520))
  expectEq "0.1 as a double" (read "Float64" "0.1") (some (.float true 4591870180066957722))
  expectEq "0.1 as a single has its own bits" (read "Float32" "0.1") (some (.float false 1036831949))
  for j in ["1.5", "-1.5", "0", "0.1", "3", "-3", "1000000", "0.000001", "123456.75", "0.00000025"] do
    same s!"the double {j}" "Float64" j
    same s!"the single {j}" "Float32" j
  same "a double keeps seventeen digits when it needs them" "Float64" "0.30000000000000004"
  same "the greatest double" "Float64" ("17976931348623157" ++ String.ofList (List.replicate 292 '0'))
  expectEq "the least double above zero" (read "Float64" "5e-324") (some (.float true 1))
  expectEq "and it is written as a number that reads back to it"
    ((round "Float64" "5e-324").toOption.bind (read "Float64")) (some (.float true 1))
  expectEq "the least single above zero" ((round "Float32" "1e-45").toOption.bind (read "Float32")) (some (.float false 1))
  same "the greatest single" "Float32" ("34028235" ++ String.ofList (List.replicate 31 '0'))
  for j in ["\"NaN\"", "\"Infinity\"", "\"-Infinity\"", "\"-0.0\""] do
    same s!"the double {j}" "Float64" j
    same s!"the single {j}" "Float32" j
  expectEq "negative zero has its sign bit" (read "Float64" "\"-0.0\"") (some (.float true 9223372036854775808))
  expectEq "infinity" (read "Float32" "\"Infinity\"") (some (.float false 2139095040))
  expectEq "a number is rounded to the nearest float" (round "Float32" "0.1000000000000000055").toOption (some "0.1")
  expectError "a number too large for a double is refused" (round "Float64" "1e999") ["Float64", "too large"]
  expectError "a number too large for a single is refused" (round "Float32" "1e39") ["Float32", "too large"]
  expectError "a float isn't other text" (round "Float64" "\"1.5\"") ["Float64"]
  expectError "nor a Bool" (round "Float64" "true") ["Float64"]
  check "a double isn't a single" (!hasType (.float true 0) (.scalar .float32) && !hasType (.float false 0) (.scalar .float64))
  check "a single has 32 bits" (!hasType (.float false 4294967296) (.scalar .float32))
  let (vs, _) := enumerate (.scalar .float64) 3 10000
  check "the search tries both zeros, both infinities and NaN" ([0, 9223372036854775808, 9218868437227405312,
    18442240474082181120, 9221120237041090560].all (fun b => vs.contains (.float true b)))
  check "and only doubles" (vs.all (fun v => hasType v (.scalar .float64)))
  let (ws, _) := enumerate (.scalar .float32) 3 10000
  check "the search's singles are singles" (ws.all (fun v => hasType v (.scalar .float32)) && ws.length > 5)

def bytes : IO Unit := do
  expectEq "Bytes is a type" ((tyE "Bytes").map Ty.show).toOption (some "Bytes")
  for j in ["\"\"", "\"AA==\"", "\"AAE=\"", "\"AAEC\"", "\"/+8=\"", "\"SGVsbG8sIHdvcmxkIQ==\""] do
    same s!"the bytes {j}" "Bytes" j
  expectEq "three bytes" (read "Bytes" "\"AAEC\"") (some (.bytes [0, 1, 2]))
  expectEq "one byte" (read "Bytes" "\"/w==\"") (some (.bytes [255]))
  for bad in ["A", "AA", "AAA", "AA=A", "A===", "AAE", "AA==AAEC", "AB==", "AAF=", "A-_=", "AA E", "AAEC="] do
    expectError s!"the Base64 text '{bad}' is refused" (round "Bytes" s!"\"{bad}\"") ["Bytes", "Base64"]
  expectError "bytes aren't a list of numbers" (round "Bytes" "[0, 1]") ["Bytes"]
  check "a byte is below 256" (!hasType (.bytes [256]) (.scalar .bytes) && hasType (.bytes [255, 0]) (.scalar .bytes))
  let (vs, _) := enumerate (.scalar .bytes) 3 10000
  check "the search tries no bytes, a zero and a 255" (vs.contains (.bytes []) && vs.contains (.bytes [0]) && vs.contains (.bytes [255]))
  check "and only bytes" (vs.all (fun v => hasType v (.scalar .bytes)))
  for n in ["Date", "Uuid"] do
    expectError s!"{n} isn't built yet" (tyE n) [n]

def run : IO Unit := do
  sized
  decimal
  floats
  bytes

end Tests.Types
