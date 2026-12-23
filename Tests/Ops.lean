import Tests.Harness
import Tests.Eval
import Flow.Graph
open Tests Flow

/-! The built-in operations: how a call is written, typed and evaluated, and each operation's edges. -/
namespace Tests.Ops
open Tests.Eval (tyOf evalOf ty)

/-- A file with one flow of one function node, whose declarations and transform are given. -/
def fileWith (decls transform : String) : Except String (List Flow) :=
  loadFlows (Lean.Json.mkObj [("flows", .arr #[Lean.Json.mkObj [
    ("name", "f"), ("start", "n"), ("types", decls), ("edges", .arr #[]),
    ("nodes", .arr #[Lean.Json.mkObj [("name", "n"), ("kind", "function"), ("in", "{ n: Int? }"),
      ("out", "| Done { n: Int }"), ("ends", .arr #["Done"]), ("transform", transform)]])]])])

/-- The value of an expression with no names in it, of the type given. -/
def value (t : String) (src : String) : Option Value := evalOf [] [] (some (ty t)) src

def text (src : String) : Option Value := value "Text" src
def int (src : String) : Option Value := value "Int" src
def bool (src : String) : Option Value := value "Bool" src
def texts (src : String) : Option Value := value "List Text" src
def ints (src : String) : Option Value := value "List Int" src
def t (s : String) : Option Value := some (.text s)
def i (n : Int) : Option Value := some (.int n)
def b (x : Bool) : Option Value := some (.bool x)
def ts (l : List String) : Option Value := some (Value.listOf (l.map .text))
def is (l : List Int) : Option Value := some (Value.listOf (l.map .int))

def calls : IO Unit := do
  let ctx : Ctx := [("in", ty "{ n: Int? }")]
  let env := fun (n : Value) => [("in", Value.recordOf [("n", n)])]
  expectEq "default of an absent value is the default" (int "default(none, 3)") (i 3)
  expectEq "default of a present value is the value" (evalOf ctx (env (Value.some (.int 5))) none "default(in.n, 3)") (i 5)
  expectEq "default of an absent field" (evalOf ctx (env Value.none) none "default(in.n, 3)") (i 3)
  expectEq "its type is the payload's" (tyOf ctx none "default(in.n, 3)").toOption (some .int)
  expectError "a call with too few arguments" (tyOf ctx none "default(in.n)") ["default", "takes"]
  expectError "a call with an argument of the wrong type" (tyOf ctx none "default(in.n, \"x\")") ["Int"]
  expectError "a call of nothing known" (tyOf ctx none "nosuch(1)") ["no operation is called nosuch"]
  expectEq "a name is still a name when no bracket follows" (tyOf [("default", .int)] none "default + 1").toOption (some .int)
  expectError "a flow that calls an operation must say language 2"
    (fileWith "" "Done { n: default(in.n, 0) }") ["calls need", "language 2"]
  check "and with it the flow loads" (fileWith "language 2" "Done { n: default(in.n, 0) }").toOption.isSome
  check "language 2 may come before types"
    (fileWith "language 2\ntype T = | A" "Done { n: default(in.n, 0) }").toOption.isSome
  expectError "no other language is known" (fileWith "language 3" "Done { n: 0 }") ["language 3"]
  check "a flow without calls needs no declaration" (fileWith "" "Done { n: 0 }").toOption.isSome

def run : IO Unit := do
  calls

end Tests.Ops
