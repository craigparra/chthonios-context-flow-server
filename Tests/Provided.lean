import Tests.Harness
import Flow
open Tests Flow

namespace Tests.Provided

def bytesTy : Ty := .scalar .bytes
def sha (args : List Expr) : Expr :=
  .provided "hash.sha256" (.cons "data" bytesTy .nil) bytesTy (args.foldr .cons .nil)
def even (args : List Expr) : Expr :=
  .provided "my.even" (.cons "n" .int .nil) .bool (args.foldr .cons .nil)
def someBytes : Expr := .scalar .bytes (.bytes [1, 2])

/-- A world that answers `my.even` and `hash.sha256`, the hash with its argument turned round. -/
def world : World := fun name _ _ args =>
  match name, args with
  | "my.even", [.int n] => some (.bool (n % 2 == 0))
  | "hash.sha256", [.bytes bs] => some (.bytes bs.reverse)
  | _, _ => none

def ints (ns : List Int) : Expr := .listLit ((ns.map (fun n => Expr.lit (.int n))).foldr .cons .nil)

def run : IO Unit := do
  -- Its type
  expectEq "a provided call has its result type" (typeOf [] none (sha [someBytes])).toOption (some bytesTy)
  expectEq "and the type that is expected, when it is that" (typeOf [] (some bytesTy) (sha [someBytes])).toOption
    (some bytesTy)
  expectError "another type expected is a fault" (typeOf [] (some .int) (sha [someBytes])) ["expected Int", "Bytes"]
  expectError "an argument too few is a fault that names the interface and what it takes" (typeOf [] none (sha []))
    ["hash.sha256", "data: Bytes", "1 argument", "0"]
  expectError "an argument too many is a fault" (typeOf [] none (sha [someBytes, someBytes]))
    ["hash.sha256", "data: Bytes", "1 argument", "2"]
  expectError "an argument of the wrong type is a fault that names the interface" (typeOf [] none (sha [.lit (.int 1)]))
    ["hash.sha256", "data: Bytes", "expected Bytes", "Int"]
  expectEq "an argument is typed with the parameter's type expected, so [] will do"
    (typeOf [] none (.provided "my.sum" (.cons "ns" (.list .int) .nil) .int (.cons (.listLit .nil) .nil))).toOption
    (some .int)
  expectError "a result type with no values is a fault"
    (typeOf [] none (.provided "my.never" .nil (.union .nil) .nil)) ["my.never", "no value"]
  let evens : Expr := .listOp .filter (ints [1, 2, 3, 4]) "x" (even [.var "x"])
  expectEq "a call types inside filter" (typeOf [] none evens).toOption (some (.list .int))
  let count : Expr := .fold (ints [1, 2, 4]) (.lit (.int 0)) "acc" "x"
    (.ite (even [.var "x"]) (.bin .add (.var "acc") (.lit (.int 1))) (.var "acc"))
  expectEq "and inside fold" (typeOf [] none count).toOption (some .int)

  -- Its meaning
  expectEq "a call is what the world answers" (eval world [] (sha [someBytes])) (some (.bytes [2, 1]))
  expectEq "the world that answers nothing leaves it stuck" (eval World.none [] (sha [someBytes])) none
  expectEq "filter asks the world for each element" (eval world [] evens)
    (some (Value.listOf [.int 2, .int 4]))
  expectEq "fold asks the world for each element" (eval world [] count) (some (.int 2))
  expectEq "a stuck argument leaves the call stuck" (eval world [] (sha [.var "nothing"])) none

  -- Which types have a value
  let scalars := Scalar.all.all (fun s => (Ty.scalar s).inhabited)
  check "every scalar type has a value" scalars
  check "Bool, Int, Text and Json have a value" ([Ty.bool, .int, .text, .opaque].all (·.inhabited))
  check "a list, an optional, a map and a set have a value, whatever they hold"
    ([Ty.list (.union .nil), Ty.opt (.union .nil), .map .int (.union .nil), .set (.union .nil)].all (·.inhabited))
  check "a union with no cases has none" (!(Ty.union .nil).inhabited)
  check "a record has one when each field has" (Ty.recordOf [("a", .int), ("b", .text)]).inhabited
  check "a record with a field that has none has none" (!(Ty.recordOf [("a", .int), ("b", .union .nil)]).inhabited)
  check "a union has one when some case has" (Ty.cases [("A", .union .nil), ("B", .int)]).inhabited
  check "a union whose every case has none has none" (!(Ty.cases [("A", .union .nil)]).inhabited)

end Tests.Provided
