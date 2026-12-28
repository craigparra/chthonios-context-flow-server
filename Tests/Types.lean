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
  -- From the review. Lean's JSON reader keeps no sign on a zero, so the number -0.0 can't be told from 0 once read.
  -- docs/language.md says so: negative zero is written as the text "-0.0".
  expectEq "the JSON number -0.0 reads as zero, as the language page says" (round "Float64" "-0.0").toOption (some "0")
  expectEq "a negative number that isn't zero keeps its sign" (round "Float64" "-0.5").toOption (some "-0.5")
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

def times : IO Unit := do
  for n in ["Date", "Time", "Instant", "Duration"] do
    expectEq s!"{n} is a type" ((tyE n).map Ty.show).toOption (some n)
  -- Dates
  expectEq "the first day of 1970 is day 0" (read "Date" "\"1970-01-01\"") (some (.int 0))
  expectEq "1 March 2000" (read "Date" "\"2000-03-01\"") (some (.int 11017))
  expectEq "29 February 2024" (read "Date" "\"2024-02-29\"") (some (.int 19782))
  expectEq "the first date" (read "Date" "\"0001-01-01\"") (some (.int (-719162)))
  expectEq "the last date" (read "Date" "\"9999-12-31\"") (some (.int 2932896))
  for j in ["1970-01-01", "2026-12-23", "2000-02-29", "2024-02-29", "1969-12-31", "0001-01-01", "9999-12-31", "1600-02-29", "0004-02-29"] do
    same s!"the date {j}" "Date" s!"\"{j}\""
  for bad in ["1900-02-29", "2023-02-29", "2100-02-29", "2026-02-30", "2026-04-31", "2026-13-01", "2026-00-10",
      "2026-01-00", "2026-1-01", "26-01-01", "0000-01-01", "10000-01-01", "2026/01/01", "2026-01-01T00:00:00Z", "", "-001-01-01"] do
    expectError s!"the date '{bad}' is refused" (round "Date" s!"\"{bad}\"") ["Date"]
  expectError "a date isn't a number" (round "Date" "0") ["Date"]
  check "a date is a day in years 1 to 9999" (hasType (.int 2932896) (.scalar .date) && !hasType (.int 2932897) (.scalar .date)
    && !hasType (.int (-719163)) (.scalar .date))
  -- Times
  for j in ["00:00:00", "13:05:00", "13:05:00.5", "23:59:59.999999999", "00:00:00.000000001", "09:08:07.123"] do
    same s!"the time {j}" "Time" s!"\"{j}\""
  expectEq "a time is nanoseconds from midnight" (read "Time" "\"00:00:01.5\"") (some (.int 1500000000))
  expectEq "zeros at the end of a fraction are read and not written" (round "Time" "\"13:05:00.500\"").toOption (some "\"13:05:00.5\"")
  expectEq "a fraction of zero isn't written" (round "Time" "\"13:05:00.000\"").toOption (some "\"13:05:00\"")
  for bad in ["24:00:00", "13:05", "13:05:60", "13:60:00", "1:05:00", "13:05:00.", "13:05:00.1234567890", "13-05-00", "13:05:00Z", ""] do
    expectError s!"the time '{bad}' is refused" (round "Time" s!"\"{bad}\"") ["Time"]
  check "a time is below a day" (hasType (.int 86399999999999) (.scalar .time) && !hasType (.int 86400000000000) (.scalar .time)
    && !hasType (.int (-1)) (.scalar .time))
  -- Instants
  for j in ["1970-01-01T00:00:00Z", "2026-12-23T13:05:00Z", "2026-12-23T13:05:00.5Z", "1969-12-31T23:59:59.999999999Z",
      "0001-01-01T00:00:00Z", "9999-12-31T23:59:59.999999999Z"] do
    same s!"the instant {j}" "Instant" s!"\"{j}\""
  expectEq "the epoch is 0" (read "Instant" "\"1970-01-01T00:00:00Z\"") (some (.int 0))
  expectEq "one nanosecond before it" (read "Instant" "\"1969-12-31T23:59:59.999999999Z\"") (some (.int (-1)))
  expectEq "an offset is brought to UTC" (round "Instant" "\"2026-12-23T15:05:00+02:00\"").toOption (some "\"2026-12-23T13:05:00Z\"")
  expectEq "an offset can change the day" (round "Instant" "\"2026-12-23T00:30:00+01:00\"").toOption (some "\"2026-12-22T23:30:00Z\"")
  expectEq "a negative offset" (round "Instant" "\"2026-12-31T23:30:00-05:30\"").toOption (some "\"2027-01-01T05:00:00Z\"")
  for bad in ["2026-12-23 13:05:00Z", "2026-12-23T13:05:00", "2026-12-23T13:05:00z", "2026-02-30T00:00:00Z",
      "2026-12-23T13:05:00+2:00", "2026-12-23T13:05:00+0200", "2026-12-23T24:00:00Z", "0001-01-01T00:00:00+01:00",
      "9999-12-31T23:59:59-01:00", "2026-12-23", "2026-12-23T13:05:00+24:00", ""] do
    expectError s!"the instant '{bad}' is refused" (round "Instant" s!"\"{bad}\"") ["Instant"]
  -- Durations
  for j in ["PT0S", "PT90S", "PT0.5S", "-PT1S", "-PT0.000000001S", "PT86400S"] do
    same s!"the duration {j}" "Duration" s!"\"{j}\""
  expectEq "a duration is nanoseconds" (read "Duration" "\"PT1.5S\"") (some (.int 1500000000))
  expectEq "minutes are read, and written as seconds" (round "Duration" "\"PT1M30S\"").toOption (some "\"PT90S\"")
  expectEq "hours are read" (round "Duration" "\"PT1H\"").toOption (some "\"PT3600S\"")
  expectEq "hours, minutes and seconds" (round "Duration" "\"-PT1H1M1.5S\"").toOption (some "\"-PT3661.5S\"")
  for bad in ["P1D", "PT", "P", "PT1.5M", "PT5", "1S", "PT1S1M", "PT1M1H", "PT1.0000000001S", "P1M", "PT-1S", "pt1s", "PT1.S", ""] do
    expectError s!"the duration '{bad}' is refused" (round "Duration" s!"\"{bad}\"") ["Duration"]
  for t in ["Date", "Time", "Instant", "Duration"] do
    match tyE t with
    | .ok ty =>
      let (vs, _) := enumerate ty 3 10000
      check s!"the search's values of {t} are of it, and there are some" (vs.all (fun v => hasType v ty) && vs.length > 4)
    | .error _ => check s!"{t} parses" false
  let (ds, _) := enumerate (.scalar .date) 3 10000
  check "the search tries the epoch, a leap day and the ends of the calendar"
    ([0, 19782, -719162, 2932896].all (fun (d : Int) => ds.contains (.int d)))
  let (ts, _) := enumerate (.scalar .time) 3 10000
  check "the search tries midnight and the last nanosecond" (ts.contains (.int 0) && ts.contains (.int 86399999999999))

/-- Every day the language holds, one by one: its year, month and day are a real date, and give the day back. With
as many real dates as days, that makes the two directions each other's inverse. -/
def calendar : IO Unit := do
  let mut bad : Nat := 0
  let mut z : Int := -719162
  while z ≤ 2932896 do
    let (y, m, d) := Calendar.civil z
    if !(Calendar.valid y m d && Calendar.daysOf y m d == z) then bad := bad + 1
    z := z + 1
  expectEq "every day from 0001-01-01 to 9999-12-31 has a real date that gives it back" bad 0
  let mut dates : Int := 0
  for y in [1:10000] do
    for m in [1:13] do
      dates := dates + Calendar.daysIn y m
  expectEq "and there are as many real dates as days" dates (2932896 + 719162 + 1)
  expectEq "1900 wasn't a leap year, 2000 and 2024 were" [Calendar.isLeap 1900, Calendar.isLeap 2000, Calendar.isLeap 2024, Calendar.isLeap 2023]
    [false, true, true, false]

def identifiers : IO Unit := do
  for n in ["Uuid", "Uri"] do
    expectEq s!"{n} is a type" ((tyE n).map Ty.show).toOption (some n)
  same "a UUID" "Uuid" "\"123e4567-e89b-12d3-a456-426614174000\""
  same "the nil UUID" "Uuid" "\"00000000-0000-0000-0000-000000000000\""
  expectEq "a UUID in upper case is read, and written in lower case"
    (round "Uuid" "\"123E4567-E89B-12D3-A456-426614174000\"").toOption (some "\"123e4567-e89b-12d3-a456-426614174000\"")
  for bad in ["123e4567-e89b-12d3-a456-42661417400", "123e4567-e89b-12d3-a456-4266141740000", "123e4567e89b12d3a456426614174000",
      "123e4567-e89b-12d3-a456-42661417400g", "123e4567-e89b-12d3-a456_426614174000", "{123e4567-e89b-12d3-a456-426614174000}", ""] do
    expectError s!"the UUID '{bad}' is refused" (round "Uuid" s!"\"{bad}\"") ["Uuid"]
  expectError "a UUID isn't a number" (round "Uuid" "5") ["Uuid"]
  check "a UUID's value is lower case" (hasType (.text "123e4567-e89b-12d3-a456-426614174000") (.scalar .uuid)
    && !hasType (.text "123E4567-E89B-12D3-A456-426614174000") (.scalar .uuid) && !hasType (.text "x") (.scalar .uuid))
  for j in ["https://example.org/a?b=c#d", "urn:isbn:0451450523", "mailto:someone@example.org", "a:", "x-y.z+w:/p"] do
    same s!"the URI {j}" "Uri" s!"\"{j}\""
  for bad in ["example.org/a", "/a/b", "", ":a", "1a:b", "http://exa mple.org", "http://example.org/\\n", "a b:c"] do
    expectError s!"the URI '{bad}' is refused" (round "Uri" s!"\"{bad}\"") ["Uri"]
  for t in ["Uuid", "Uri"] do
    match tyE t with
    | .ok ty =>
      let (vs, _) := enumerate ty 3 10000
      check s!"the search's values of {t} are of it, and there are two or more" (vs.all (fun v => hasType v ty) && vs.length > 1)
    | .error _ => check s!"{t} parses" false

def maps : IO Unit := do
  expectEq "a map is a type" ((tyE "Map Text Int").map Ty.show).toOption (some "Map Text Int")
  expectEq "a map of lists" ((tyE "Map Date List Text?").map Ty.show).toOption (some "Map Date List (Text)?")
  expectEq "a map in a record" ((tyE "{ units: Map Text Int, tags: Set Text }").map Ty.show).toOption
    (some "{units: Map Text Int, tags: Set Text}")
  expectEq "a set is a type" ((tyE "Set Int").map Ty.show).toOption (some "Set Int")
  expectError "a record isn't a key" (tyE "Map { a: Int } Int") ["line 1", "key", "{a: Int}"]
  expectError "a Bool isn't a key" (tyE "Map Bool Int") ["key", "Bool"]
  expectError "a Decimal isn't a key, since 1.0 and 1.00 are the same number" (tyE "Map Decimal Int") ["key", "Decimal"]
  expectError "a list isn't an element of a set" (tyE "Set List Int") ["Set", "List Int"]
  for k in ["Int", "Int8", "UInt64", "Text", "Date", "Time", "Instant", "Duration", "Uuid", "Uri"] do
    check s!"{k} is a key" (tyE s!"Map {k} Bool").toOption.isSome
  -- A map whose key is text is a JSON object.
  same "a map by text" "Map Text Int" "{\"a\":1,\"b\":2}"
  same "an empty map" "Map Text Int" "{}"
  expectEq "its value is its entries in the order of their keys" (read "Map Text Int" "{\"b\":2,\"a\":1}")
    (some (.list (.cons (.record (.cons "key" (.text "a") (.cons "value" (.int 1) .nil)))
      (.cons (.record (.cons "key" (.text "b") (.cons "value" (.int 2) .nil))) .nil))))
  expectEq "keys out of order are put in order" (round "Map Text Int" "{\"b\":2,\"a\":1,\"c\":0}").toOption
    (some "{\"a\":1,\"b\":2,\"c\":0}")
  expectEq "text keys are in the order of their code points" (round "Map Text Int" "{\"b\":1,\"B\":2,\"a\":3,\"\":4}").toOption
    (some "{\"\":4,\"B\":2,\"a\":3,\"b\":1}")
  same "a map by UUID is an object" "Map Uuid Bool" "{\"123e4567-e89b-12d3-a456-426614174000\":true}"
  expectError "two UUID keys that differ only in case are the same key"
    (round "Map Uuid Bool" "{\"123e4567-e89b-12d3-a456-426614174000\":true,\"123E4567-e89b-12d3-a456-426614174000\":false}") ["twice"]
  expectError "a key that isn't of the key type" (round "Map Uuid Bool" "{\"x\":true}") ["key", "Uuid"]
  expectError "a value that isn't of the value type" (round "Map Text Int" "{\"a\":\"x\"}") ["a", "Int"]
  expectError "a map by text isn't an array" (round "Map Text Int" "[]") ["Map Text Int", "object"]
  -- A map with any other key is an array of pairs.
  same "a map by number" "Map Int Text" "[{\"key\":-1,\"value\":\"a\"},{\"key\":10,\"value\":\"b\"}]"
  same "an empty map by number" "Map Int Text" "[]"
  expectEq "pairs out of order are put in order, as numbers" (round "Map Int Text" "[{\"key\":10,\"value\":\"b\"},{\"key\":9,\"value\":\"a\"}]").toOption
    (some "[{\"key\":9,\"value\":\"a\"},{\"key\":10,\"value\":\"b\"}]")
  same "a map by date" "Map Date Int" "[{\"key\":\"1999-12-31\",\"value\":1},{\"key\":\"2000-01-01\",\"value\":2}]"
  expectError "the same key twice is refused" (round "Map Int Text" "[{\"key\":1,\"value\":\"a\"},{\"key\":1,\"value\":\"b\"}]") ["twice", "1"]
  expectError "a pair without its value" (round "Map Int Text" "[{\"key\":1}]") ["value"]
  expectError "a map by number isn't an object" (round "Map Int Text" "{}") ["Map Int Text", "array"]
  -- Sets
  same "a set" "Set Int" "[-1,2,10]"
  same "an empty set" "Set Text" "[]"
  expectEq "a set out of order is put in order" (round "Set Int" "[10,2,-1]").toOption (some "[-1,2,10]")
  expectError "the same element twice is refused" (round "Set Text" "[\"a\",\"b\",\"a\"]") ["twice", "a"]
  expectError "an element of the wrong type" (round "Set Int" "[1,\"a\"]") ["Int"]
  -- The test of the type
  let entry (k v : Value) : Value := .record (.cons "key" k (.cons "value" v .nil))
  let mapTy := Ty.map .text .int
  check "entries in order are a map" (hasType (Value.listOf [entry (.text "a") (.int 1), entry (.text "b") (.int 2)]) mapTy)
  check "entries out of order aren't" (!hasType (Value.listOf [entry (.text "b") (.int 1), entry (.text "a") (.int 2)]) mapTy)
  check "nor the same key twice" (!hasType (Value.listOf [entry (.text "a") (.int 1), entry (.text "a") (.int 2)]) mapTy)
  check "nor a value of the wrong type" (!hasType (Value.listOf [entry (.text "a") (.text "x")]) mapTy)
  check "a set in order is a set" (hasType (Value.listOf [.int 1, .int 2]) (.set .int) && !hasType (Value.listOf [.int 2, .int 1]) (.set .int)
    && !hasType (Value.listOf [.int 1, .int 1]) (.set .int))
  for t in ["Map Text Int", "Map Int8 Bool", "Set Int", "Set Text", "Map Date Set Uuid"] do
    match tyE t with
    | .ok ty =>
      let (vs, _) := enumerate ty 3 200
      check s!"the search's values of {t} are of it" (vs.all (fun v => hasType v ty))
      check s!"and include the empty one, one entry and two" ([0, 1, 2].all (fun n => vs.any (fun v => match v with
        | .list l => l.toList.length == n
        | _ => false)))
    | .error _ => check s!"{t} parses" false

def run : IO Unit := do
  maps
  identifiers
  calendar
  sized
  decimal
  floats
  bytes
  times

end Tests.Types
