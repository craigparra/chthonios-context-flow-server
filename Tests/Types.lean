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
  for n in ["Float64", "Bytes", "Date", "Uuid"] do
    expectError s!"{n} isn't built yet" (tyE n) [n]

def run : IO Unit := do
  sized
  decimal

end Tests.Types
