import Tests.Harness
import Flow.Parse
import Flow.Json
import Flow.Typing
import Flow.Eval
open Tests Flow

namespace Tests.Eval

def types : TyEnv := (parseTypes "type Result = | Completed | Failed").toOption.getD []
def ty (src : String) : Ty := (parseTy types src).toOption.getD .bool
def inTy : Ty := ty "{ from: { check: Text, task: Text }, results: List Result? }"
def outTy : Ty := ty "| NotMine | Summarise { name: Text } | Wait"

def completion : String :=
"if in.from.task != \"check-corpus\" then NotMine
else if any(in.results, r => r == none) then Wait
else Summarise { name: in.from.check ++ \"-final\" }"

def val (t : Ty) (json : String) : Value :=
  ((Lean.Json.parse json).bind (Value.fromJson t)).toOption.getD (.bool false)

/-- The type of `src` under `ctx`, with an expected type or none. -/
def tyOf (ctx : Ctx) (expect : Option Ty) (src : String) : Except String Ty :=
  (parseExpr src).bind (typeOf ctx expect)

/-- Checks `src`, evaluates it, and checks the value has the type that was found. -/
def evalOf (ctx : Ctx) (env : Env) (expect : Option Ty) (src : String) : Option Value :=
  match (parseExpr src).bind (fun e => (typeOf ctx expect e).map (fun t => (e, t))) with
  | .ok (e, t) => (eval World.none env e).filter (fun v => hasType v t)
  | .error _ => none

def inVal (task : String) (results : String) : Value :=
  val inTy ("{\"from\": {\"check\": \"c1\", \"task\": \"" ++ task ++ "\"}, \"results\": " ++ results ++ "}")

def run : IO Unit := do
  let ctx : Ctx := [("in", inTy)]
  expectEq "the completion transform has the out type" (tyOf ctx (some outTy) completion).toOption (some outTy)
  let go := fun task results => evalOf ctx [("in", inVal task results)] (some outTy) completion
  expectEq "it waits while a place is empty" (go "check-corpus" "[{\"tag\":\"Completed\"}, null]") (some (Value.tag0 "Wait"))
  expectEq "it isn't its check" (go "other" "[]") (some (Value.tag0 "NotMine"))
  expectEq "it summarises when every place is filled"
    (go "check-corpus" "[{\"tag\":\"Completed\"}, {\"tag\":\"Failed\"}]")
    (some (.tag "Summarise" (Value.recordOf [("name", .text "c1-final")])))
  expectEq "it summarises an empty check" (go "check-corpus" "[]")
    (some (.tag "Summarise" (Value.recordOf [("name", .text "c1-final")])))

  expectError "1 + text is refused" (tyOf [] none "1 + \"a\"") ["Int", "Text"]
  expectError "a condition must be a Bool" (tyOf [] none "if 1 then 2 else 3") ["Bool"]
  expectError "branches must agree" (tyOf [] none "if true then 2 else \"a\"") ["Int", "Text"]
  let r : Ctx := [("r", ty "Result?")]
  expectError "a match that misses a case" (tyOf r none "match r { none => 0 }") ["some"]
  expectError "a match with a case twice" (tyOf r none "match r { none => 0 none => 1 some x => 2 }") ["none", "twice"]
  expectError "a match with a case the union lacks" (tyOf r none "match r { none => 0 some x => 1 Other => 2 }") ["Other"]
  expectError "a match on something that isn't a union" (tyOf [] none "match 1 { none => 0 }") ["union"]
  expectError "a field the record lacks" (tyOf ctx none "in.from.nope") ["nope"]
  expectError "a field of something that isn't a record" (tyOf [] none "1.x") ["record"]
  expectError "a tag the expected union lacks" (tyOf [] (some outTy) "Done") ["Done"]
  expectError "a tag with nothing expected" (tyOf [] none "Done") ["Done"]
  expectError "a name that isn't bound" (tyOf [] none "x + 1") ["x"]
  expectError "the expected type is enforced" (tyOf [] (some .text) "1") ["Text", "Int"]
  expectError "an empty list with nothing expected" (tyOf [] none "[]") ["list"]
  expectError "== needs one type" (tyOf [] none "1 == \"a\"") ["Int", "Text"]
  expectError "a record's fields in the wrong order" (tyOf [] (some (ty "{ a: Int, b: Int }")) "{ b: 1, a: 2 }") ["a"]

  expectEq "an empty list against an expected list type" (tyOf [] (some (ty "List Int")) "[]").toOption (some (.list .int))
  expectEq "length is an Int" (tyOf [("xs", ty "List Text")] none "length(xs)").toOption (some .int)
  expectEq "length of an empty list" (evalOf [("xs", ty "List Text")] [("xs", Value.listOf [])] none "length(xs)") (some (.int 0))
  expectEq "fold sums" (evalOf [] [] none "fold([1,2,3], 0, acc, x => acc + x)") (some (.int 6))
  expectEq "filter" (evalOf [] [] none "filter([1,2,3], x => 1 < x)") (some (Value.listOf [.int 2, .int 3]))
  expectEq "map" (evalOf [] [] none "map([1,2], x => x * 10)") (some (Value.listOf [.int 10, .int 20]))
  expectEq "all on an empty list" (evalOf [] [] (some .bool) "all(filter([1], x => x < 0), x => x == 5)") (some (.bool true))
  expectEq "any" (evalOf [] [] none "any([1,2], x => x == 2)") (some (.bool true))
  expectEq "let" (evalOf [] [] none "let x = 2 in x * x") (some (.int 4))
  expectEq "an inner let shadows an outer name" (evalOf [] [] none "let x = 2 in let x = 5 in x") (some (.int 5))
  expectEq "a lambda's name shadows an outer one" (evalOf [] [] none "let x = 9 in map([1], x => x + 1)") (some (Value.listOf [.int 2]))
  expectEq "match binds the payload" (evalOf [("r", ty "Int?")] [("r", Value.some (.int 4))] none "match r { none => 0 some x => x + 1 }") (some (.int 5))
  expectEq "match takes the none arm" (evalOf [("r", ty "Int?")] [("r", Value.none)] none "match r { some x => x none => 0 }") (some (.int 0))
  expectEq "++ joins text" (evalOf [] [] none "\"a\" ++ \"b\"") (some (.text "ab"))
  expectEq "++ joins lists" (evalOf [] [] none "[1] ++ [2]") (some (Value.listOf [.int 1, .int 2]))
  expectEq "<= and -" (evalOf [] [] none "3 - 5 <= -2") (some (.bool true))
  expectEq "!= on records" (evalOf [] [] none "{ a: 1 } != { a: 2 }") (some (.bool true))
  expectEq "and, or, not" (evalOf [] [] none "not (true and false) or false") (some (.bool true))
  expectEq "a record and its field" (evalOf [] [] none "{ a: 1, b: \"x\" }.b") (some (.text "x"))
  expectEq "eval is stuck on an unbound name" (eval World.none [] (.var "x")) none

end Tests.Eval
