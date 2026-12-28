import Tests.Harness
import Tests.Eval
import Tests.Types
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
  -- The language's version is major.minor. A minor only adds, a major may break. This program reads 1.0, and a
  -- flow needn't say so.
  check "a flow that calls an operation needs no declaration" (fileWith "" "Done { n: default(in.n, 0) }").toOption.isSome
  check "nor does one that uses sort_by"
    (fileWith "" "Done { n: length(sort_by([3, 1], x => x)) }").toOption.isSome
  check "a flow may say language 1" (fileWith "language 1" "Done { n: default(in.n, 0) }").toOption.isSome
  check "or language 1.0, before its types"
    (fileWith "language 1.0\ntype T = | A" "Done { n: default(in.n, 0) }").toOption.isSome
  expectError "a later minor is newer than this program" (fileWith "language 1.1" "Done { n: 0 }")
    ["language 1.1", "newer", "reads language 1.0"]
  expectError "a later major is newer too" (fileWith "language 2" "Done { n: 0 }") ["language 2.0", "newer", "reads language 1.0"]
  expectError "language 0 isn't one" (fileWith "language 0" "Done { n: 0 }") ["language 0.0", "reads language 1.0"]
  expectError "a version is two numbers at most" (fileWith "language 1.0.0" "Done { n: 0 }") ["line 1"]
  expectError "a version is numbers" (fileWith "language one" "Done { n: 0 }") ["a version", "major.minor"]
  expectError "the declaration comes first" (fileWith "type T = | A\nlanguage 1" "Done { n: 0 }") ["line 2"]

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
  expectError "a text operation given a number" (Tests.Eval.tyOf [] none "upper(3)") ["upper(Text)", "expected Text, found Int"]

def some' (v : Value) : Option Value := some (Value.some v)
def absent : Option Value := some Value.none

def listOps : IO Unit := do
  -- get, first, last
  expectEq "get" (value "Int?" "get([10, 20, 30], 1)") (some' (.int 20))
  expectEq "get past the end is absent" (value "Int?" "get([10, 20, 30], 3)") absent
  expectEq "get before the start is absent" (value "Int?" "get([10, 20, 30], 0 - 1)") absent
  expectEq "get from nothing is absent" (value "Text?" "get([], 0)") absent
  expectEq "first" (value "Text?" "first([\"a\", \"b\"])") (some' (.text "a"))
  expectEq "first of nothing is absent" (value "Text?" "first([])") absent
  expectEq "last" (value "Text?" "last([\"a\", \"b\"])") (some' (.text "b"))
  expectEq "last of nothing is absent" (value "Int?" "last([])") absent
  -- take, drop
  expectEq "take" (ints "take([1, 2, 3], 2)") (is [1, 2])
  expectEq "take more than there is" (ints "take([1, 2, 3], 9)") (is [1, 2, 3])
  expectEq "take fewer than none" (ints "take([1, 2, 3], 0 - 2)") (is [])
  expectEq "drop" (ints "drop([1, 2, 3], 2)") (is [3])
  expectEq "drop more than there is" (ints "drop([1, 2, 3], 9)") (is [])
  expectEq "drop fewer than none" (ints "drop([1, 2, 3], 0 - 2)") (is [1, 2, 3])
  -- reverse, distinct, flatten
  expectEq "reverse" (ints "reverse([1, 2, 3])") (is [3, 2, 1])
  expectEq "reverse of nothing" (ints "reverse([])") (is [])
  expectEq "distinct keeps first occurrences" (ints "distinct([3, 1, 3, 2, 1])") (is [3, 1, 2])
  expectEq "distinct on records" (value "List { a: Int }" "distinct([{ a: 1 }, { a: 1 }, { a: 2 }])")
    (some (Value.listOf [Value.recordOf [("a", .int 1)], Value.recordOf [("a", .int 2)]]))
  expectEq "flatten" (ints "flatten([[1, 2], [], [3]])") (is [1, 2, 3])
  expectEq "flatten of nothing" (ints "flatten([])") (is [])
  -- contains and index_of, on a list
  expectEq "contains on a list" (bool "contains([1, 2, 3], 2)") (b true)
  expectEq "a list doesn't contain" (bool "contains([\"a\"], \"b\")") (b false)
  expectEq "an empty list contains nothing" (bool "contains(drop([1], 1), 1)") (b false)
  expectError "an empty list written out has no type of its own" (Tests.Eval.tyOf [] none "contains([], 1)") ["contains", "empty list"]
  expectEq "contains on text still works" (bool "contains(\"abc\", \"b\")") (b true)
  expectEq "index_of on a list is the first" (value "Int?" "index_of([5, 6, 5], 5)") (some' (.int 0))
  expectEq "index_of on a list, further in" (value "Int?" "index_of([5, 6, 7], 7)") (some' (.int 2))
  expectEq "index_of something a list lacks" (value "Int?" "index_of([5, 6], 9)") absent
  expectError "contains with an element of another type" (Tests.Eval.tyOf [] none "contains([1, 2], \"a\")") ["contains"]
  -- sort, sort_by
  expectEq "sort numbers" (ints "sort([3, 0 - 1, 2, 3])") (is [-1, 2, 3, 3])
  expectEq "sort text by code point" (texts "sort([\"b\", \"a\", \"B\", \"é\", \"\"])") (ts ["", "B", "a", "b", "é"])
  expectEq "sort of nothing" (texts "sort([])") (ts [])
  expectError "sort of records is refused" (Tests.Eval.tyOf [] none "sort([{ a: 1 }])") ["sort", "takes"]
  let rows := "[{ n: 2, t: \"a\" }, { n: 1, t: \"b\" }, { n: 2, t: \"c\" }]"
  expectEq "sort_by is stable" (texts s!"map(sort_by({rows}, x => x.n), x => x.t)") (ts ["b", "a", "c"])
  expectEq "sort_by a text key" (ints s!"map(sort_by({rows}, x => x.t ++ \"!\"), x => x.n)") (is [2, 1, 2])
  expectEq "sort_by of nothing" (ints "sort_by(drop([1], 1), x => x)") (is [])
  expectError "sort_by a key that has no order" (Tests.Eval.tyOf [] none s!"sort_by({rows}, x => x)") ["sort_by", "Int", "Text"]
  -- range, sum
  expectEq "range" (ints "range(2, 5)") (is [2, 3, 4])
  expectEq "range from below zero" (ints "range(0 - 2, 1)") (is [-2, -1, 0])
  expectEq "an empty range" (ints "range(5, 5)") (is [])
  expectEq "a backwards range is empty" (ints "range(5, 2)") (is [])
  expectEq "sum" (int "sum([1, 2, 3])") (i 6)
  expectEq "sum of nothing" (int "sum([])") (i 0)

def has (text word : String) : Bool := (text.splitOn word).length > 1

def intOps : IO Unit := do
  expectEq "div rounds toward negative infinity" (value "Int?" "div(7, 2)") (some' (.int 3))
  expectEq "div of a negative number" (value "Int?" "div(0 - 7, 2)") (some' (.int (-4)))
  expectEq "div by a negative number" (value "Int?" "div(7, 0 - 2)") (some' (.int (-4)))
  expectEq "div of two negatives" (value "Int?" "div(0 - 7, 0 - 2)") (some' (.int 3))
  expectEq "mod has the sign of the divisor" (value "Int?" "mod(0 - 7, 2)") (some' (.int 1))
  expectEq "mod by a negative number" (value "Int?" "mod(7, 0 - 2)") (some' (.int (-1)))
  expectEq "mod of an exact division" (value "Int?" "mod(6, 3)") (some' (.int 0))
  expectEq "div by zero is absent" (value "Int?" "div(1, 0)") absent
  expectEq "mod by zero is absent" (value "Int?" "mod(1, 0)") absent
  expectEq "abs" (int "abs(0 - 5) + abs(5) + abs(0)") (i 10)
  expectEq "min" (int "min(3, 0 - 2)") (i (-2))
  expectEq "max" (int "max(3, 0 - 2)") (i 3)
  -- Sized integers
  expectEq "to_int8 of a number that fits" (value "Int8?" "to_int8(127)") (some' (.int 127))
  expectEq "to_int8 of one that doesn't is absent" (value "Int8?" "to_int8(128)") absent
  expectEq "to_uint8 below zero is absent" (value "UInt8?" "to_uint8(0 - 1)") absent
  expectEq "to_uint64 at its greatest" (value "UInt64?" "to_uint64(18446744073709551615)") (some' (.int 18446744073709551615))
  expectEq "to_int64 past its greatest is absent" (value "Int64?" "to_int64(9223372036854775808)") absent
  let ctx : Ctx := [("x", ty "Int8"), ("y", ty "UInt16")]
  let env : Env := [("x", .int 5), ("y", .int 7)]
  expectEq "to_int brings a sized integer to Int" (evalOf ctx env (some .int) "to_int(x) + to_int(y)") (i 12)
  expectError "arithmetic isn't on a sized integer, and the fault says what to write" (tyOf ctx none "x + 1") ["+ isn't for Int8", "to_int(x)"]
  expectError "nor is a comparison" (tyOf ctx none "x < 1") ["< isn't for Int8", "to_int(x)"]
  expectError "an operator a Uuid lacks doesn't suggest to_int" (tyOf [("u", ty "Uuid")] none "u < u") ["< isn't for Uuid"]
  check "which a Uuid has no use for" (match tyOf [("u", ty "Uuid")] none "u < u" with | .error e => !has e "to_int" | .ok _ => false)
  expectError "to_int of an Int is refused, by name" (tyOf ctx none "to_int(3)") ["to_int", "takes"]
  expectError "to_int8 of text is refused, by name" (tyOf ctx none "to_int8(\"1\")") ["to_int8"]
  expectEq "a whole number is a sized integer where one is expected" (value "Int8" "5") (i 5)
  expectError "unless it doesn't fit" (tyOf [] (some (ty "Int8")) "300") ["Int8", "300"]
  expectEq "sized integers compare for equality" (evalOf ctx env (some .bool) "x == 5") (b true)
  expectEq "an optional sized integer has a default" (evalOf ctx env (some (ty "Int8")) "default(to_int8(200), x)") (i 5)

def dec (u : Int) (scale : Nat) : Option Value := some (.decimal u scale)

def decimalOps : IO Unit := do
  expectEq "a decimal literal" (value "Decimal" "Decimal \"12.50\"") (dec 1250 2)
  expectError "a literal that doesn't read is a fault where it is written"
    (parseExpr "if true then Decimal \"1e3\" else Decimal \"1\"") ["line 1", "Decimal", "1e3"]
  expectError "a literal of a type with none" (parseExpr "Frob \"x\"") ["Frob"]
  expectEq "+ gives the larger scale" (value "Decimal" "Decimal \"1.10\" + Decimal \"2.2\"") (dec 330 2)
  expectEq "- gives the larger scale" (value "Decimal" "Decimal \"1.10\" - Decimal \"2.2\"") (dec (-110) 2)
  expectEq "* gives the sum of the scales" (value "Decimal" "Decimal \"1.10\" * Decimal \"2.2\"") (dec 2420 3)
  expectEq "== is the same value, scale and all" (value "Bool" "Decimal \"1.0\" == Decimal \"1.00\"") (b false)
  expectEq "<= compares the numbers" (value "Bool" "Decimal \"1.0\" <= Decimal \"1.00\" and Decimal \"1.00\" <= Decimal \"1.0\"") (b true)
  expectEq "< compares the numbers" (value "Bool" "Decimal \"1.0\" < Decimal \"1.00\"") (b false)
  expectEq "< across scales" (value "Bool" "Decimal \"-0.5\" < Decimal \"0.25\"") (b true)
  expectError "a Decimal and an Int don't add" (tyOf [] none "Decimal \"1.5\" + 1") ["Decimal", "Int"]
  expectError "nor an Int and a Decimal" (tyOf [] none "1 + Decimal \"1.5\"") ["Decimal", "Int"]
  expectError "and isn't for decimals" (tyOf [] none "Decimal \"1\" and Decimal \"1\"") ["Bool"]
  expectError "a bare number isn't a duration or a date, only a sized integer"
    (tyOf [("d", .scalar .duration)] none "d + 5") ["Duration", "Int"]
  -- Rounding to scale 0, on a tie and either side of it, in each mode.
  let modes := ["HalfEven", "HalfUp", "Down", "Up", "Floor", "Ceiling"]
  let table : List (String × List Int) := [
    ("2.5", [2, 3, 2, 3, 2, 3]), ("3.5", [4, 4, 3, 4, 3, 4]), ("-2.5", [-2, -3, -2, -3, -3, -2]),
    ("-3.5", [-4, -4, -3, -4, -4, -3]), ("2.4999", [2, 2, 2, 3, 2, 3]), ("2.5001", [3, 3, 2, 3, 2, 3]),
    ("-2.4999", [-2, -2, -2, -3, -3, -2]), ("-2.5001", [-3, -3, -2, -3, -3, -2]), ("2.0", [2, 2, 2, 2, 2, 2]),
    ("-2.0", [-2, -2, -2, -2, -2, -2]), ("0.5", [0, 1, 0, 1, 0, 1]), ("-0.5", [0, -1, 0, -1, -1, 0])]
  for (x, wants) in table do
    for (m, want) in modes.zip wants do
      expectEq s!"round({x}, 0, {m})" (value "Decimal" s!"round(Decimal \"{x}\", 0, {m})") (dec want 0)
  expectEq "round to two places" (value "Decimal" "round(Decimal \"2.345\", 2, HalfEven)") (dec 234 2)
  expectEq "round to two places, half up" (value "Decimal" "round(Decimal \"2.345\", 2, HalfUp)") (dec 235 2)
  expectEq "round to a larger scale adds zeros" (value "Decimal" "round(Decimal \"1.5\", 3, HalfEven)") (dec 1500 3)
  expectEq "a negative scale is scale 0" (value "Decimal" "round(Decimal \"15.5\", 0 - 1, HalfUp)") (dec 16 0)
  expectError "a mode that isn't one" (tyOf [] none "round(Decimal \"1\", 0, Sideways)") ["Sideways"]
  expectEq "divide" (value "Decimal?" "divide(Decimal \"1\", Decimal \"3\", 4, HalfEven)") (some' (.decimal 3333 4))
  expectEq "divide rounds the last place" (value "Decimal?" "divide(Decimal \"2\", Decimal \"3\", 4, HalfEven)") (some' (.decimal 6667 4))
  expectEq "divide of a negative, to the floor" (value "Decimal?" "divide(Decimal \"-1\", Decimal \"3\", 2, Floor)") (some' (.decimal (-34) 2))
  expectEq "divide by a negative, toward zero" (value "Decimal?" "divide(Decimal \"1\", Decimal \"-3\", 2, Down)") (some' (.decimal (-33) 2))
  expectEq "divide with scales" (value "Decimal?" "divide(Decimal \"1.50\", Decimal \"0.5\", 1, HalfEven)") (some' (.decimal 30 1))
  expectEq "divide on a tie" (value "Decimal?" "divide(Decimal \"1\", Decimal \"8\", 2, HalfEven)") (some' (.decimal 12 2))
  expectEq "divide by zero is absent" (value "Decimal?" "divide(Decimal \"1\", Decimal \"0\", 2, HalfEven)") absent
  expectEq "divide by zero with a scale is absent" (value "Decimal?" "divide(Decimal \"1\", Decimal \"0.00\", 2, HalfEven)") absent
  expectEq "to_decimal" (value "Decimal" "to_decimal(0 - 5)") (dec (-5) 0)
  expectEq "scale" (int "scale(Decimal \"12.50\") + scale(Decimal \"7\")") (i 2)
  expectEq "to_text of a decimal" (text "to_text(Decimal \"12.50\") ++ \" \" ++ to_text(Decimal \"-0.05\") ++ \" \" ++ to_text(to_decimal(0))") (t "12.50 -0.05 0")
  expectEq "parse_decimal" (value "Decimal?" "parse_decimal(\"12.50\")") (some' (.decimal 1250 2))
  for bad in ["-0.0", "+1", "1e3", ".5", "5.", "", "01"] do
    expectEq s!"parse_decimal of '{bad}' is absent" (value "Decimal?" s!"parse_decimal(\"{bad}\")") absent
  expectEq "to_text of a sized integer" (evalOf [("x", ty "Int8")] [("x", .int (-5))] (some .text) "to_text(x)") (t "-5")
  expectEq "sum of decimals by fold" (value "Decimal" "fold([Decimal \"1.5\", Decimal \"2.25\"], Decimal \"0\", a, d => a + d)") (dec 375 2)

def floatOps : IO Unit := do
  expectEq "a float literal" (value "Float64" "Float64 \"1.5\"") (some (.float true 4609434218613702656))
  expectEq "a single literal" (value "Float32" "Float32 \"1.5\"") (some (.float false 1069547520))
  expectError "a float literal that isn't a number" (parseExpr "Float64 \"abc\"") ["Float64"]
  expectEq "zero isn't negative zero" (value "Bool" "Float64 \"0\" == Float64 \"-0.0\"") (b false)
  expectEq "negative zero is below zero" (value "Bool" "Float64 \"-0.0\" < Float64 \"0\"") (b true)
  expectEq "a NaN equals itself" (value "Bool" "Float64 \"NaN\" == Float64 \"NaN\"") (b true)
  expectEq "NaN is above infinity" (value "Bool" "Float64 \"Infinity\" < Float64 \"NaN\"") (b true)
  expectEq "negative infinity is below every number" (value "Bool" "Float32 \"-Infinity\" < Float32 \"-340282350000000000000000000000000000000\"") (b true)
  expectEq "negative numbers are in order" (value "Bool" "Float64 \"-2.5\" < Float64 \"-1.5\" and Float64 \"-1.5\" <= Float64 \"1.5\"") (b true)
  expectEq "<= of a float and itself" (value "Bool" "Float32 \"0.1\" <= Float32 \"0.1\"") (b true)
  expectError "floats don't add" (tyOf [] none "Float64 \"1\" + Float64 \"1\"") ["+", "Float64"]
  expectError "a single and a double don't compare" (tyOf [] none "Float32 \"1\" < Float64 \"1\"") ["Float32", "Float64"]

def bytesOps : IO Unit := do
  let bs (l : List Nat) : Option Value := some (.bytes l)
  expectEq "a bytes literal" (value "Bytes" "Bytes \"AAEC\"") (bs [0, 1, 2])
  expectError "a bytes literal that isn't Base64" (parseExpr "Bytes \"A\"") ["Bytes", "Base64"]
  expectEq "size of bytes" (int "size(Bytes \"AAEC\") + size(Bytes \"\")") (i 3)
  expectEq "size of text still counts code points" (int "size(\"héllo\")") (i 5)
  expectEq "++ joins bytes" (value "Bytes" "Bytes \"AAEC\" ++ Bytes \"/w==\"") (bs [0, 1, 2, 255])
  expectError "++ of bytes and text" (tyOf [] none "Bytes \"AAEC\" ++ \"x\"") ["Bytes", "Text"]
  expectEq "slice of bytes" (value "Bytes" "slice(Bytes \"AAEC\", 1, 3)") (bs [1, 2])
  expectEq "slice outside the bytes" (value "Bytes" "slice(Bytes \"AAEC\", 0 - 5, 99)") (bs [0, 1, 2])
  expectEq "slice with its ends crossed is empty" (value "Bytes" "slice(Bytes \"AAEC\", 2, 1)") (bs [])
  expectEq "slice of text still works" (text "slice(\"hello\", 1, 3)") (t "el")
  expectEq "to_hex is lower case" (text "to_hex(Bytes \"/+8A\")") (t "ffef00")
  expectEq "to_hex of no bytes" (text "to_hex(Bytes \"\")") (t "")
  expectEq "from_hex takes either case" (value "Bytes?" "from_hex(\"FfeF00\")") (some' (.bytes [255, 239, 0]))
  expectEq "from_hex of nothing" (value "Bytes?" "from_hex(\"\")") (some' (.bytes []))
  expectEq "from_hex of a letter past f is absent" (value "Bytes?" "from_hex(\"0g\")") absent
  expectEq "from_hex of an odd length is absent" (value "Bytes?" "from_hex(\"abc\")") absent
  expectEq "to_base64" (text "to_base64(Bytes \"AAE=\")") (t "AAE=")
  expectEq "from_base64" (value "Bytes?" "from_base64(\"SGk=\")") (some' (.bytes [72, 105]))
  expectEq "from_base64 of one character is absent" (value "Bytes?" "from_base64(\"a\")") absent
  expectEq "from_base64 without its padding is absent" (value "Bytes?" "from_base64(\"SGk\")") absent
  expectEq "hex there and back" (value "Bytes?" "from_hex(to_hex(Bytes \"SGVsbG8=\"))") (some' (.bytes [72, 101, 108, 108, 111]))
  expectError "size of a number" (tyOf [] none "size(3)") ["size", "Text", "Bytes"]

def timeOps : IO Unit := do
  let date (j : String) : Option Value := some (Tests.Eval.val (.scalar .date) s!"\"{j}\"")
  let opt (j : String) : Option Value := (date j).map Value.some
  expectEq "a date literal" (value "Date" "Date \"2026-12-23\"") (date "2026-12-23")
  expectError "a date that isn't one is a fault where it is written" (parseExpr "Date \"2026-02-30\"") ["line 1", "Date", "2026-02-30"]
  expectEq "add_days" (value "Date?" "add_days(Date \"2026-12-31\", 1)") (opt "2027-01-01")
  expectEq "add_days to a leap day" (value "Date?" "add_days(Date \"2024-02-28\", 1)") (opt "2024-02-29")
  expectEq "add_days past a leap day" (value "Date?" "add_days(Date \"2024-02-28\", 2)") (opt "2024-03-01")
  expectEq "add_days where there is no leap day" (value "Date?" "add_days(Date \"1900-02-28\", 1)") (opt "1900-03-01")
  expectEq "add_days backwards across a year" (value "Date?" "add_days(Date \"2026-01-01\", 0 - 1)") (opt "2025-12-31")
  expectEq "add_days past the last date is absent" (value "Date?" "add_days(Date \"9999-12-31\", 1)") absent
  expectEq "add_days before the first date is absent" (value "Date?" "add_days(Date \"0001-01-01\", 0 - 1)") absent
  expectEq "days_between counts forward" (int "days_between(Date \"2026-01-01\", Date \"2026-12-23\")") (i 356)
  expectEq "days_between counts backward" (int "days_between(Date \"2026-12-23\", Date \"2026-01-01\")") (i (-356))
  expectEq "days_between across a leap year" (int "days_between(Date \"2024-01-01\", Date \"2025-01-01\")") (i 366)
  expectEq "year, month, day" (int "year(Date \"2026-12-23\") * 10000 + month(Date \"2026-12-23\") * 100 + day(Date \"2026-12-23\")") (i 20261223)
  expectEq "year, month, day of the first date" (int "year(Date \"0001-01-01\") * 10000 + month(Date \"0001-01-01\") * 100 + day(Date \"0001-01-01\")") (i 10101)
  expectEq "day of a leap day" (int "month(Date \"2000-02-29\") * 100 + day(Date \"2000-02-29\")") (i 229)
  expectEq "23 December 2026 is a Wednesday" (int "weekday(Date \"2026-12-23\")") (i 3)
  expectEq "1 January 1970 was a Thursday" (int "weekday(Date \"1970-01-01\")") (i 4)
  expectEq "1 January 2000 was a Saturday" (int "weekday(Date \"2000-01-01\")") (i 6)
  expectEq "the first date is a Monday" (int "weekday(Date \"0001-01-01\")") (i 1)
  expectEq "a Sunday is 7" (int "weekday(Date \"2026-12-27\")") (i 7)
  expectEq "dates compare" (value "Bool" "Date \"2026-12-23\" < Date \"2026-12-24\" and Date \"2026-12-23\" <= Date \"2026-12-23\"") (b true)
  expectEq "date_to_text" (text "date_to_text(Date \"0033-04-05\")") (t "0033-04-05")
  expectEq "parse_date" (value "Date?" "parse_date(\"2026-12-23\")") (opt "2026-12-23")
  expectEq "parse_date of no date is absent" (value "Date?" "parse_date(\"2026-2-3\")") absent
  expectEq "parse_date of 29 February 1900 is absent" (value "Date?" "parse_date(\"1900-02-29\")") absent
  -- Times
  expectEq "hour, minute, second, nanosecond" (int "hour(Time \"13:05:09.000000007\") * 1000000 + minute(Time \"13:05:09.000000007\") * 10000 + second(Time \"13:05:09.000000007\") * 100 + nanosecond(Time \"13:05:09.000000007\")") (i 13050907)
  expectEq "the last nanosecond of the day" (int "nanosecond(Time \"23:59:59.999999999\")") (i 999999999)
  expectEq "times compare" (value "Bool" "Time \"09:00:00\" < Time \"13:05:00\"") (b true)
  expectEq "time_to_text" (text "time_to_text(Time \"13:05:00.250\")") (t "13:05:00.25")
  expectEq "parse_time" (value "Time?" "parse_time(\"00:00:01\")") (some' (.int 1000000000))
  expectEq "parse_time of 24:00:00 is absent" (value "Time?" "parse_time(\"24:00:00\")") absent
  -- Instants
  expectEq "instant of a date and a time" (text "instant_to_text(instant(Date \"2026-12-23\", Time \"13:05:00\"))") (t "2026-12-23T13:05:00Z")
  expectEq "instant at the end of the calendar" (text "instant_to_text(instant(Date \"9999-12-31\", Time \"23:59:59.999999999\"))") (t "9999-12-31T23:59:59.999999999Z")
  expectEq "instant at its start" (text "instant_to_text(instant(Date \"0001-01-01\", Time \"00:00:00\"))") (t "0001-01-01T00:00:00Z")
  expectEq "date_of" (value "Date" "date_of(Instant \"2026-12-23T13:05:00Z\")") (date "2026-12-23")
  expectEq "date_of before 1970" (value "Date" "date_of(Instant \"1969-12-31T23:59:59.5Z\")") (date "1969-12-31")
  expectEq "time_of before 1970" (text "time_to_text(time_of(Instant \"1969-12-31T23:59:59.5Z\"))") (t "23:59:59.5")
  expectEq "date_of and time_of undo instant" (value "Bool" "instant(date_of(Instant \"1969-07-20T20:17:40Z\"), time_of(Instant \"1969-07-20T20:17:40Z\")) == Instant \"1969-07-20T20:17:40Z\"") (b true)
  expectEq "the difference of two instants is a duration" (text "duration_to_text(Instant \"2026-12-23T13:05:00Z\" - Instant \"2026-12-23T13:03:30Z\")") (t "PT90S")
  expectEq "and can be negative" (text "duration_to_text(Instant \"2026-12-23T13:03:30Z\" - Instant \"2026-12-23T13:05:00Z\")") (t "-PT90S")
  expectEq "add_duration" (value "Bool" "add_duration(Instant \"2026-12-31T23:59:30Z\", seconds(90)) == some(Instant \"2027-01-01T00:01:00Z\")") (b true)
  expectEq "add_duration backwards" (value "Bool" "add_duration(Instant \"1970-01-01T00:00:00Z\", seconds(0 - 1)) == some(Instant \"1969-12-31T23:59:59Z\")") (b true)
  expectEq "add_duration past the calendar is absent" (value "Instant?" "add_duration(Instant \"9999-12-31T23:59:59Z\", seconds(1))") absent
  expectEq "add_duration before the calendar is absent" (value "Instant?" "add_duration(Instant \"0001-01-01T00:00:00Z\", nanoseconds(0 - 1))") absent
  expectEq "instants compare" (value "Bool" "Instant \"1969-12-31T23:59:59Z\" < Instant \"1970-01-01T00:00:00Z\"") (b true)
  expectEq "parse_instant" (value "Bool" "parse_instant(\"2026-12-23T15:05:00+02:00\") == some(Instant \"2026-12-23T13:05:00Z\")") (b true)
  expectEq "parse_instant without a zone is absent" (value "Instant?" "parse_instant(\"2026-12-23T13:05:00\")") absent
  expectError "an instant and a duration don't add with +" (tyOf [] none "Instant \"1970-01-01T00:00:00Z\" + seconds(1)") ["+", "Instant"]
  expectError "instants don't add" (tyOf [] none "Instant \"1970-01-01T00:00:00Z\" + Instant \"1970-01-01T00:00:00Z\"") ["+", "Instant"]
  -- Durations
  expectEq "seconds" (value "Bool" "seconds(90) == Duration \"PT90S\"") (b true)
  expectEq "nanoseconds" (value "Bool" "nanoseconds(500000000) == Duration \"PT0.5S\"") (b true)
  expectEq "durations add" (text "duration_to_text(seconds(90) + Duration \"PT0.5S\")") (t "PT90.5S")
  expectEq "durations subtract" (text "duration_to_text(seconds(1) - seconds(90))") (t "-PT89S")
  expectEq "a duration times a whole number" (text "duration_to_text(Duration \"PT1.5S\" * 3)") (t "PT4.5S")
  expectError "a whole number times a duration isn't written that way round" (tyOf [] none "3 * seconds(1)") ["Int", "Duration"]
  expectError "durations don't multiply" (tyOf [] none "seconds(1) * seconds(1)") ["Int", "Duration"]
  expectEq "durations compare" (value "Bool" "seconds(0 - 1) < seconds(0) and seconds(1) <= seconds(1)") (b true)
  expectEq "to_seconds rounds toward negative infinity" (int "to_seconds(Duration \"PT1.5S\") * 10 + to_seconds(Duration \"-PT1.5S\")") (i 8)
  expectEq "to_nanoseconds" (int "to_nanoseconds(Duration \"-PT1.5S\")") (i (-1500000000))
  expectEq "parse_duration" (value "Bool" "parse_duration(\"PT1M30S\") == some(seconds(90))") (b true)
  expectEq "parse_duration of a day is absent" (value "Duration?" "parse_duration(\"P1D\")") absent
  expectError "to_text isn't for a date" (tyOf [] none "to_text(Date \"2026-12-23\")") ["to_text"]

def idOps : IO Unit := do
  expectEq "a UUID literal" (value "Uuid" "Uuid \"123E4567-e89b-12d3-a456-426614174000\"") (some (.text "123e4567-e89b-12d3-a456-426614174000"))
  expectError "a UUID literal that isn't one" (parseExpr "Uuid \"123\"") ["Uuid", "123"]
  expectEq "two UUIDs are equal whatever case they were written in"
    (value "Bool" "Uuid \"123E4567-E89B-12D3-A456-426614174000\" == Uuid \"123e4567-e89b-12d3-a456-426614174000\"") (b true)
  expectEq "to_text of a UUID" (text "to_text(Uuid \"123E4567-e89b-12d3-a456-426614174000\")") (t "123e4567-e89b-12d3-a456-426614174000")
  expectEq "parse_uuid" (value "Bool" "parse_uuid(\"123E4567-e89b-12d3-a456-426614174000\") == some(Uuid \"123e4567-e89b-12d3-a456-426614174000\")") (b true)
  expectEq "parse_uuid of other text is absent" (value "Uuid?" "parse_uuid(\"123\")") absent
  expectEq "a URI literal" (value "Uri" "Uri \"https://example.org/a\"") (some (.text "https://example.org/a"))
  expectEq "to_text of a URI" (text "to_text(Uri \"urn:isbn:0451450523\")") (t "urn:isbn:0451450523")
  expectEq "parse_uri" (value "Bool" "parse_uri(\"https://example.org/a\") == some(Uri \"https://example.org/a\")") (b true)
  expectEq "parse_uri without a scheme is absent" (value "Uri?" "parse_uri(\"example.org\")") absent
  expectEq "parse_uri with a space is absent" (value "Uri?" "parse_uri(\"http://a b\")") absent
  expectError "a UUID isn't text" (tyOf [] none "Uuid \"123e4567-e89b-12d3-a456-426614174000\" ++ \"x\"") ["Uuid"]
  expectError "UUIDs have no order by <" (tyOf [] none "Uuid \"123e4567-e89b-12d3-a456-426614174000\" < Uuid \"123e4567-e89b-12d3-a456-426614174000\"") ["<", "Uuid"]

def mapOps : IO Unit := do
  let json (t src : String) : Option String := (value t src).map (fun v => (v.toJson (ty t)).compress)
  -- `e`, `d` and `n` are empty: `to_map([])` and `to_set([])` have a type only where one is expected.
  let ctx : Ctx := [("m", ty "Map Text Int"), ("s", ty "Set Int"), ("e", ty "Map Text Int"), ("d", ty "Map Date Int"), ("n", ty "Set Int")]
  let env : Env := [("m", Tests.Eval.val (ty "Map Text Int") "{\"a\":1,\"c\":3}"), ("s", Tests.Eval.val (ty "Set Int") "[1,3]"),
    ("e", Value.listOf []), ("d", Value.listOf []), ("n", Value.listOf [])]
  let on (t src : String) : Option String := (evalOf ctx env (some (ty t)) src).map (fun v => (v.toJson (ty t)).compress)
  expectEq "an empty map" (json "Map Text Int" "to_map([])") (some "{}")
  expectError "an empty map has a type only where one is expected" (tyOf [] none "keys(to_map([]))") ["empty list"]
  expectEq "a fold starts from an empty map where the result's type is known"
    (json "Map Text Int" "fold([\"b\", \"a\", \"b\"], to_map([]), acc, w => put(acc, w, default(lookup(acc, w), 0) + 1))") (some "{\"a\":1,\"b\":2}")
  expectEq "to_map puts entries in order" (json "Map Text Int" "to_map([{ key: \"b\", value: 2 }, { key: \"a\", value: 1 }])") (some "{\"a\":1,\"b\":2}")
  expectEq "to_map keeps the last of a key" (json "Map Text Int" "to_map([{ key: \"a\", value: 1 }, { key: \"a\", value: 9 }])") (some "{\"a\":9}")
  expectEq "lookup" (on "Int?" "lookup(m, \"c\")") (some "3")
  expectEq "lookup of a key that isn't there is absent" (on "Int?" "lookup(m, \"b\")") (some "null")
  expectEq "has_key" (on "Bool" "has_key(m, \"a\") and not has_key(m, \"b\")") (some "true")
  expectEq "put adds a key in its place" (on "Map Text Int" "put(m, \"b\", 2)") (some "{\"a\":1,\"b\":2,\"c\":3}")
  expectEq "put before every key" (on "Map Text Int" "put(m, \"\", 0)") (some "{\"\":0,\"a\":1,\"c\":3}")
  expectEq "put after every key" (on "Map Text Int" "put(m, \"z\", 26)") (some "{\"a\":1,\"c\":3,\"z\":26}")
  expectEq "put of a key that is there replaces its value" (on "Map Text Int" "put(m, \"a\", 9)") (some "{\"a\":9,\"c\":3}")
  expectEq "remove" (on "Map Text Int" "remove(m, \"a\")") (some "{\"c\":3}")
  expectEq "remove of a key that isn't there changes nothing" (on "Bool" "remove(m, \"b\") == m") (some "true")
  expectEq "keys are in order" (on "List Text" "keys(put(put(e, \"b\", 2), \"a\", 1))") (some "[\"a\",\"b\"]")
  expectEq "values are in the order of their keys" (on "List Int" "values(put(put(e, \"b\", 2), \"a\", 1))") (some "[1,2]")
  expectEq "entries" (on "List { key: Text, value: Int }" "entries(m)") (some "[{\"key\":\"a\",\"value\":1},{\"key\":\"c\",\"value\":3}]")
  expectEq "size of a map" (on "Int" "size(m) + size(e) + size(remove(m, \"a\"))") (some "3")
  expectEq "two maps built in different orders are equal"
    (on "Bool" "put(put(e, \"a\", 1), \"c\", 3) == m and put(put(e, \"c\", 3), \"a\", 1) == m") (some "true")
  expectEq "to_map of a map's entries is the map" (on "Bool" "to_map(entries(m)) == m") (some "true")
  expectEq "a map by number keeps its keys in the order of the numbers"
    (json "Map Int Text" "put(put(put(to_map([]), 10, \"ten\"), 9, \"nine\"), 0 - 1, \"minus\")")
    (some "[{\"key\":-1,\"value\":\"minus\"},{\"key\":9,\"value\":\"nine\"},{\"key\":10,\"value\":\"ten\"}]")
  expectEq "a map by date" (on "List Date" "keys(put(put(d, Date \"2026-12-23\", 1), Date \"1999-01-01\", 2))")
    (some "[\"1999-01-01\",\"2026-12-23\"]")
  expectError "put of a value of the wrong type" (tyOf ctx none "put(m, \"a\", \"x\")") ["put"]
  expectError "lookup by a key of the wrong type" (tyOf ctx none "lookup(m, 1)") ["lookup"]
  expectError "to_map of entries whose key isn't a key type" (tyOf [] none "to_map([{ key: true, value: 1 }])") ["to_map"]
  expectError "a list isn't indexed by lookup" (tyOf [] none "lookup([1, 2], 0)") ["lookup"]
  expectEq "get still indexes a list of entries" (on "Int?" "get(map(entries(m), e => e.value), 1)") (some "3")
  -- Sets
  expectEq "to_set puts elements in order and keeps one of each" (json "Set Int" "to_set([3, 1, 3])") (some "[1,3]")
  expectEq "an empty set" (json "Set Text" "to_set([])") (some "[]")
  expectEq "has" (on "Bool" "has(s, 3) and not has(s, 2)") (some "true")
  expectEq "add puts an element in its place" (on "Set Int" "add(s, 2)") (some "[1,2,3]")
  expectEq "add of an element that is there changes nothing" (on "Bool" "add(s, 3) == s") (some "true")
  expectEq "add at either end" (on "Set Int" "add(add(s, 0 - 5), 9)") (some "[-5,1,3,9]")
  expectEq "remove from a set" (on "Set Int" "remove(s, 1)") (some "[3]")
  expectEq "union keeps one of each" (on "Set Int" "union(s, to_set([3, 2, 0]))") (some "[0,1,2,3]")
  expectEq "union with an empty set" (on "Bool" "union(s, n) == s and union(n, s) == s") (some "true")
  expectEq "intersect" (on "Set Int" "intersect(s, to_set([3, 2, 0]))") (some "[3]")
  expectEq "intersect with nothing in common" (on "Set Int" "intersect(s, to_set([2]))") (some "[]")
  expectEq "size of a set" (on "Int" "size(s) + size(n)") (some "2")
  expectEq "to_list" (on "List Int" "to_list(add(s, 2))") (some "[1,2,3]")
  expectEq "a set of text is in the order of its code points" (json "Set Text" "to_set([\"b\", \"B\", \"a\"])") (some "[\"B\",\"a\",\"b\"]")
  expectEq "two sets built in different orders are equal" (on "Bool" "to_set([3, 1]) == s") (some "true")
  expectError "to_set of what can't be put in order" (tyOf [] none "to_set([true])") ["to_set"]
  expectError "union of sets of different types" (tyOf ctx none "union(s, to_set([\"a\"]))") ["union"]
  expectError "has on a list" (tyOf [] none "has([1], 1)") ["has"]

def jsonOps : IO Unit := do
  expectEq "Json and Opaque are one type" (Tests.Types.tyE "Json").toOption (Tests.Types.tyE "Opaque").toOption
  expectEq "it is shown as Json" ((Tests.Types.tyE "{ a: Opaque }").map Ty.show).toOption (some "{a: Json}")
  let ctx : Ctx := [("j", ty "Json")]
  let on (json t src : String) : Option String :=
    (evalOf ctx [("j", Tests.Eval.val (ty "Json") json)] (some (ty t)) src).map (fun v => (v.toJson (ty t)).compress)
  let doc := "{\"name\":\"Ada\",\"age\":36,\"ok\":true,\"tags\":[\"a\",2,null],\"ratio\":1.5,\"whole\":1.0,\"nothing\":null}"
  expectEq "get by name" (on doc "Json?" "get(j, \"name\")") (some "\"Ada\"")
  expectEq "get of a name that isn't there is absent" (on doc "Json?" "get(j, \"missing\")") (some "null")
  expectEq "get of a name whose value is null is null, not absent" (on doc "Bool" "get(j, \"nothing\") == none") (some "false")
  expectEq "get on an array is absent" (on "[1,2]" "Json?" "get(j, \"0\")") (some "null")
  expectEq "get on a list still indexes it" (on doc "Int?" "get([10, 20], 1)") (some "20")
  expectEq "at" (on "[10,20,30]" "Json?" "at(j, 2)") (some "30")
  expectEq "at past the end is absent" (on "[10,20,30]" "Json?" "at(j, 3)") (some "null")
  expectEq "at below zero is absent" (on "[10,20,30]" "Json?" "at(j, 0 - 1)") (some "null")
  expectEq "at on an object is absent" (on doc "Json?" "at(j, 0)") (some "null")
  expectEq "as_text" (on "\"hi\"" "Text?" "as_text(j)") (some "\"hi\"")
  expectEq "as_text of a number is absent" (on "5" "Text?" "as_text(j)") (some "null")
  expectEq "as_int" (on "-5" "Int?" "as_int(j)") (some "-5")
  expectEq "as_int of 1.5 is absent" (on "1.5" "Int?" "as_int(j)") (some "null")
  expectEq "as_int of 1.0 is 1" (on "1.0" "Int?" "as_int(j)") (some "1")
  expectEq "as_int of text is absent" (on "\"5\"" "Int?" "as_int(j)") (some "null")
  expectEq "as_bool" (on "true" "Bool?" "as_bool(j)") (some "true")
  expectEq "as_bool of null is absent" (on "null" "Bool?" "as_bool(j)") (some "null")
  expectEq "as_list" (on "[1,\"a\",null]" "(List Json)?" "as_list(j)") (some "[1,\"a\",null]")
  expectEq "as_list of an object is absent" (on doc "Bool" "as_list(j) == none") (some "true")
  expectEq "through an object, a list and a text"
    (on doc "Text?" "as_text(default(at(default(get(j, \"tags\"), j), 0), j))") (some "\"a\"")
  expectEq "to_json reads text" (on doc "Json?" "to_json(\" { \\\"b\\\" : 1 , \\\"a\\\" : [ ] } \")") (some "{\"a\":[],\"b\":1}")
  expectEq "to_json of what isn't JSON is absent" (on doc "Json?" "to_json(\"{\")") (some "null")
  expectEq "to_text of JSON is its compact text, keys in order" (on "{\"b\":1,\"a\":[true,null]}" "Text" "to_text(j)") (some "\"{\\\"a\\\":[true,null],\\\"b\\\":1}\"")
  expectEq "two JSON values are equal whatever the order of their keys"
    (on "{\"b\":1,\"a\":2}" "Bool" "to_json(\"{\\\"a\\\":2,\\\"b\\\":1}\") == some(j)") (some "true")
  expectError "get on JSON by a number" (tyOf ctx none "get(j, 0)") ["get"]
  expectError "as_text of text" (tyOf ctx none "as_text(\"x\")") ["as_text"]

def restOps : IO Unit := do
  let json (t src : String) : Option String := (value t src).map (fun v => (v.toJson (ty t)).compress)
  expectEq "zip pairs the elements" (json "List { first: Int, second: Text }" "zip([1, 2], [\"a\", \"b\"])")
    (some "[{\"first\":1,\"second\":\"a\"},{\"first\":2,\"second\":\"b\"}]")
  expectEq "zip is as long as the shorter" (int "length(zip([1, 2, 3], [\"a\"])) + length(zip([1], [\"a\", \"b\"]))") (i 2)
  expectEq "zip with an empty list is empty" (int "length(zip([1, 2], filter([1], x => false)))") (i 0)
  expectEq "the parts of a pair" (int "fold(zip([1, 2], [10, 20]), 0, acc, p => acc + p.first * p.second)") (i 50)
  expectError "zip of a list and a number" (tyOf [] none "zip([1], 2)") ["zip"]
  expectEq "sort of dates" (json "List Date" "sort([Date \"2026-12-23\", Date \"1999-01-01\", Date \"2024-02-29\"])")
    (some "[\"1999-01-01\",\"2024-02-29\",\"2026-12-23\"]")
  expectEq "sort of decimals is by number, and keeps equal numbers in their order"
    (json "List Decimal" "sort([Decimal \"2.5\", Decimal \"1.00\", Decimal \"-3\", Decimal \"1.0\"])") (some "[\"-3\",\"1.00\",\"1.0\",\"2.5\"]")
  expectEq "sort of floats is by the total order"
    (json "List Float64" "sort([Float64 \"NaN\", Float64 \"1.5\", Float64 \"-Infinity\", Float64 \"0\", Float64 \"-0.0\"])")
    (some "[\"-Infinity\",\"-0.0\",0,1.5,\"NaN\"]")
  expectEq "sort of durations" (json "List Duration" "sort([seconds(5), seconds(0 - 1), seconds(0)])") (some "[\"-PT1S\",\"PT0S\",\"PT5S\"]")
  expectEq "sort of sized integers" (evalOf [("xs", ty "List Int8")] [("xs", Value.listOf [.int 5, .int (-128), .int 0])] (some (ty "List Int8")) "sort(xs)")
    (some (Value.listOf [.int (-128), .int 0, .int 5]))
  expectEq "sort of numbers, as before" (json "List Int" "sort([3, 1, 2])") (some "[1,2,3]")
  expectEq "sort of text, as before" (json "List Text" "sort([\"b\", \"B\", \"a\"])") (some "[\"B\",\"a\",\"b\"]")
  expectError "sort of what has no order" (tyOf [] none "sort([true, false])") ["sort"]
  expectError "sort of records" (tyOf [] none "sort([{ a: 1 }])") ["sort"]
  expectEq "sort_by a date" (json "List { d: Date, n: Int }" "sort_by([{ d: Date \"2026-01-02\", n: 1 }, { d: Date \"2026-01-01\", n: 2 }], r => r.d)")
    (some "[{\"d\":\"2026-01-01\",\"n\":2},{\"d\":\"2026-01-02\",\"n\":1}]")
  expectEq "sort_by a decimal" (json "List { p: Decimal }" "sort_by([{ p: Decimal \"2.5\" }, { p: Decimal \"1.25\" }], r => r.p)")
    (some "[{\"p\":\"1.25\"},{\"p\":\"2.5\"}]")
  expectError "sort_by a Bool" (tyOf [] none "sort_by([1], x => true)") ["sort_by", "Bool"]

/-- Every operation is in the language page's table, so that a writer of flows can find it. -/
def documented : IO Unit := do
  let readme ← IO.FS.readFile "docs/language.md"
  for op in Op.all do
    check s!"the language page's table has {op.name}" (has readme s!"`{op.name}(")
  check "the language page's table has sort_by" (has readme "`sort_by(")
  expectEq "Op.all lists every operation once" (Op.all.map (·.name)).eraseDups.length Op.all.length
  for op in Op.all do
    expectEq s!"{op.name} is found by its name" (Op.ofName? op.name) (some op)

def run : IO Unit := do
  calls
  textOps
  listOps
  intOps
  decimalOps
  floatOps
  bytesOps
  timeOps
  idOps
  mapOps
  jsonOps
  restOps
  documented

end Tests.Ops
