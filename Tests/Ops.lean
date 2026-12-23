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
  expectError "arithmetic isn't on a sized integer" (tyOf ctx none "x + 1") ["Int", "Int8"]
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

/-- Every operation is in the README's table, so that a writer of flows can find it. -/
def documented : IO Unit := do
  let readme ← IO.FS.readFile "README.md"
  for op in Op.all do
    check s!"the README's table has {op.name}" (has readme s!"`{op.name}(")
  check "the README's table has sort_by" (has readme "`sort_by(")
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
  documented

end Tests.Ops
