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

def textOps : IO Unit := do
  expectEq "size counts code points" (int "size(\"é😀\")") (i 2)
  expectEq "size of nothing" (int "size(\"\")") (i 0)
  -- split
  expectEq "split on a space" (texts "split(\"one two\", \" \")") (ts ["one", "two"])
  expectEq "split keeps what lies between repeated delimiters" (texts "split(\"a  b\", \" \")") (ts ["a", "", "b"])
  expectEq "split with delimiters at the edges" (texts "split(\",a,,b\", \",\")") (ts ["", "a", "", "b"])
  expectEq "split of a trailing delimiter" (texts "split(\"a,\", \",\")") (ts ["a", ""])
  expectEq "split of only delimiters" (texts "split(\"  \", \" \")") (ts ["", "", ""])
  expectEq "split of nothing" (texts "split(\"\", \",\")") (ts [""])
  expectEq "split by nothing is the text" (texts "split(\"abc\", \"\")") (ts ["abc"])
  expectEq "split by a longer delimiter" (texts "split(\"a--b-c\", \"--\")") (ts ["a", "b-c"])
  expectEq "split takes the leftmost match" (texts "split(\"aaa\", \"aa\")") (ts ["", "a"])
  expectEq "split on a delimiter that isn't ASCII" (texts "split(\"é→😀\", \"→\")") (ts ["é", "😀"])
  -- join
  expectEq "join" (text "join([\"a\", \"\", \"b\"], \" \")") (t "a  b")
  expectEq "join of nothing" (text "join([], \",\")") (t "")
  expectEq "join of one" (text "join([\"a\"], \",\")") (t "a")
  expectEq "join undoes split" (text "join(split(\",a,,b\", \",\"), \",\")") (t ",a,,b")
  -- trim
  expectEq "trim" (text "trim(\" \\t a b \\n\")") (t "a b")
  expectEq "trim of only space" (text "trim(\"  \")") (t "")
  expectEq "trim leaves other space alone" (text "trim(\"\u00a0a\")") (t "\u00a0a")
  -- contains, starts_with, ends_with
  expectEq "contains" (bool "contains(\"hello\", \"ell\")") (b true)
  expectEq "contains nothing" (bool "contains(\"hello\", \"\")") (b true)
  expectEq "doesn't contain" (bool "contains(\"hello\", \"elo\")") (b false)
  expectEq "starts_with" (bool "starts_with(\"hello\", \"he\")") (b true)
  expectEq "doesn't start with" (bool "starts_with(\"hello\", \"el\")") (b false)
  expectEq "ends_with" (bool "ends_with(\"hello\", \"lo\")") (b true)
  expectEq "a text ends with itself" (bool "ends_with(\"lo\", \"lo\")") (b true)
  expectEq "doesn't end with something longer" (bool "ends_with(\"lo\", \"hello\")") (b false)
  -- replace
  expectEq "replace every one" (text "replace(\"a-b-c\", \"-\", \"+\")") (t "a+b+c")
  expectEq "replace without overlap, left to right" (text "replace(\"aaa\", \"aa\", \"b\")") (t "ba")
  expectEq "replace nothing changes nothing" (text "replace(\"abc\", \"\", \"x\")") (t "abc")
  expectEq "replace with nothing" (text "replace(\"a b\", \" \", \"\")") (t "ab")
  -- slice
  expectEq "slice" (text "slice(\"hello\", 1, 3)") (t "el")
  expectEq "slice counts code points" (text "slice(\"é😀x\", 1, 2)") (t "😀")
  expectEq "slice from before the start" (text "slice(\"hello\", 0 - 5, 2)") (t "he")
  expectEq "slice past the end" (text "slice(\"hello\", 3, 99)") (t "lo")
  expectEq "slice that ends before it starts" (text "slice(\"hello\", 3, 1)") (t "")
  expectEq "slice wholly outside" (text "slice(\"hello\", 9, 12)") (t "")
  -- index_of
  expectEq "index_of" (value "Int?" "index_of(\"hello\", \"l\")") (some (Value.some (.int 2)))
  expectEq "index_of counts code points" (value "Int?" "index_of(\"é😀x\", \"x\")") (some (Value.some (.int 2)))
  expectEq "index_of something absent" (value "Int?" "index_of(\"hello\", \"z\")") (some Value.none)
  expectEq "index_of nothing" (value "Int?" "index_of(\"hello\", \"\")") (some (Value.some (.int 0)))
  -- chars, upper, lower
  expectEq "chars" (texts "chars(\"é😀\")") (ts ["é", "😀"])
  expectEq "chars of nothing" (texts "chars(\"\")") (ts [])
  expectEq "upper is for ASCII letters only" (text "upper(\"aé-z1\")") (t "Aé-Z1")
  expectEq "lower is for ASCII letters only" (text "lower(\"AÉ-Z1\")") (t "aÉ-z1")
  -- to_text, parse_int
  expectEq "to_text of a number" (text "to_text(0 - 42)") (t "-42")
  expectEq "to_text of a Bool" (text "to_text(1 < 2)") (t "true")
  expectError "to_text of text is refused" (Tests.Eval.tyOf [] none "to_text(\"a\")") ["to_text", "takes"]
  expectEq "parse_int" (value "Int?" "parse_int(\"42\")") (some (Value.some (.int 42)))
  expectEq "parse_int with a sign and zeros" (value "Int?" "parse_int(\"-007\")") (some (Value.some (.int (-7))))
  expectEq "parse_int of a large number" (value "Int?" "parse_int(\"123456789012345678901234567890\")")
    (some (Value.some (.int 123456789012345678901234567890)))
  for bad in ["", "+1", "1 ", " 1", "-", "1.0", "１"] do
    expectEq s!"parse_int of {repr bad} is absent" (value "Int?" s!"parse_int({repr bad})") (some Value.none)
  expectError "a text operation given a number" (Tests.Eval.tyOf [] none "size(3)") ["size(Text)", "expected Text, found Int"]

def run : IO Unit := do
  calls
  textOps

end Tests.Ops
