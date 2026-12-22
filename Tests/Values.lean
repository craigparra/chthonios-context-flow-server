import Tests.Harness
import Flow.Syntax
import Flow.Json
import Flow.Enumerate
open Tests Flow

namespace Tests.Values

def js (s : String) : Lean.Json := (Lean.Json.parse s).toOption.getD .null

def roundTrip (t : Ty) (v : Value) : Bool :=
  match Value.fromJson t (v.toJson t) with
  | .ok v' => v' == v
  | .error _ => false

def resultTy : Ty := Ty.cases [("Completed", Ty.unit), ("Failed", Ty.unit)]
def recTy : Ty := Ty.recordOf [("check", .text), ("results", .list (Ty.opt resultTy)), ("n", .int), ("ok", .bool), ("raw", .opaque)]
def recVal : Value := Value.recordOf [
  ("check", .text "c1"),
  ("results", Value.listOf [Value.some (Value.tag0 "Completed"), Value.none]),
  ("n", .int (-7)), ("ok", .bool true), ("raw", .opaque "{\"a\":[1,2]}")]

def run : IO Unit := do
  check "round trip: every constructor" (roundTrip recTy recVal)
  check "round trip: union with a payload"
    (roundTrip (Ty.cases [("Summarise", Ty.recordOf [("name", .text)]), ("NotMine", Ty.unit)])
      (.tag "Summarise" (Value.recordOf [("name", .text "c1-final")])))
  expectEq "a case without a payload has no value field"
    ((Value.tag0 "Completed").toJson resultTy).compress "{\"tag\":\"Completed\"}"
  expectError "Int refuses 1.5" (Value.fromJson .int (js "1.5")) ["whole"]
  expectEq "Int keeps a very large number exactly"
    (Value.fromJson .int (js "10000000000000000000000000000000000000000")).toOption
    (some (.int 10000000000000000000000000000000000000000))
  expectEq "Text keeps quotes, backslashes and accents"
    (Value.fromJson .text (js "\"a \\\"quoted\\\" \\\\ é\"")).toOption
    (some (.text "a \"quoted\" \\ é"))
  check "Text survives printing" (roundTrip .text (.text "a \"quoted\" \\ é"))
  expectError "a missing field is named"
    (Value.fromJson (Ty.recordOf [("check", .text), ("task", .text)]) (js "{\"check\": \"c\"}")) ["task"]
  expectError "an unknown case is named" (Value.fromJson resultTy (js "{\"tag\": \"Nope\"}")) ["Nope"]
  expectError "a wrong shape says what was expected" (Value.fromJson .bool (js "3")) ["Bool"]
  expectEq "an optional reads null as none"
    (Value.fromJson (Ty.opt .int) (js "null")).toOption (some Value.none)
  expectEq "an optional reads a value as some"
    (Value.fromJson (Ty.opt .int) (js "3")).toOption (some (Value.some (.int 3)))
  expectEq "an optional prints none as null" ((Value.none).toJson (Ty.opt .int)).compress "null"
  expectEq "opaque keeps its JSON, keys sorted"
    (Value.fromJson .opaque (js "{\"b\": 1, \"a\": [true]}")).toOption
    (some (.opaque "{\"a\":[true],\"b\":1}"))

  let (bs, cutB) := enumerate .bool 1 100
  check "enumerate Bool: both, not cut short" (bs.length == 2 && bs.contains (.bool true) && bs.contains (.bool false) && !cutB)
  let (ls, _) := enumerate (.list .bool) 2 100
  check "enumerate List Bool: [], [true], [true,false]"
    (ls.contains (Value.listOf []) && ls.contains (Value.listOf [.bool true])
      && ls.contains (Value.listOf [.bool true, .bool false]))
  expectEq "enumerate List: the empty list comes first" ls.head? (some (Value.listOf []))
  let (is, _) := enumerate .int 1 100
  expectEq "enumerate Int: 0, 1, -1" is [.int 0, .int 1, .int (-1)]
  let (big, cut) := enumerate (.list (.list .int)) 4 10
  check "enumerate stops at its cap and says so" (big.length ≤ 10 && cut)
  let (us, _) := enumerate resultTy 1 100
  expectEq "enumerate a union: every case" us [Value.tag0 "Completed", Value.tag0 "Failed"]
  for t in [recTy, Ty.list (Ty.opt resultTy), Ty.cases [("A", .int), ("B", Ty.recordOf [("x", .bool)])]] do
    let (vs, _) := enumerate t 2 200
    check "every enumerated value round trips" (!vs.isEmpty && vs.all (roundTrip t))

end Tests.Values
