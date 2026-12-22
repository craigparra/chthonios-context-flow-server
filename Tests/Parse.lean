import Tests.Harness
import Flow.Parse
open Tests Flow

namespace Tests.Parse

def completion : String :=
"if in.from.task != \"check-corpus\" then NotMine
else if any(in.results, r => r == none) then Wait  -- not yet
else Summarise { name: in.from.check ++ \"-final\" }"

def i (n : Int) : Expr := .lit (.int n)
def v (x : String) : Expr := .var x

def run : IO Unit := do
  expectEq "List Int? is a list of optionals" (parseTy [] "List Int?").toOption (some (.list (Ty.opt .int)))
  expectEq "(List Int)? is an optional list" (parseTy [] "(List Int)?").toOption (some (Ty.opt (.list .int)))
  expectError "Int?? is refused" (parseTy [] "Int??") ["?"]
  expectEq "a record type" (parseTy [] "{ check: Text, n: Int }").toOption
    (some (Ty.recordOf [("check", .text), ("n", .int)]))
  expectEq "a union type with a payload" (parseTy [] "| NotMine | Summarise { name: Text }").toOption
    (some (Ty.cases [("NotMine", Ty.unit), ("Summarise", Ty.recordOf [("name", .text)])]))
  expectError "a field twice is refused" (parseTy [] "{ a: Int, a: Text }") ["a", "twice"]
  expectError "a case twice is refused" (parseTy [] "| A | A") ["A", "twice"]
  expectEq "type definitions" (parseTypes "type Result = | Completed | Failed").toOption
    (some [("Result", Ty.cases [("Completed", Ty.unit), ("Failed", Ty.unit)])])
  expectEq "a definition may use an earlier or a later one"
    ((parseTypes "type A = List B\ntype B = Int").map (·.lookup "A")).toOption
    (some (some (.list .int)))
  expectError "a type that refers to itself" (parseTypes "type A = List A") ["A", "itself"]
  expectError "two types that refer to each other" (parseTypes "type A = B\ntype B = A") ["itself"]
  expectError "a type defined twice" (parseTypes "type A = Int\ntype A = Text") ["A", "twice"]
  expectError "an unknown type name is named" (parseTy [] "List Nope") ["Nope"]
  expectEq "a name from the definitions is replaced"
    ((parseTypes "type Result = | Completed | Failed").bind (parseTy · "List Result?")).toOption
    (some (.list (Ty.opt (Ty.cases [("Completed", Ty.unit), ("Failed", Ty.unit)]))))
  expectError "an optional of an optional through a name"
    ((parseTypes "type A = Int?").bind (parseTy · "A?")) ["?"]

  match parseExpr completion with
  | .ok (.ite _ _ (.ite _ (.tag "Wait" _) (.tag "Summarise" (.record _)))) => check "the completion transform parses" true
  | .ok e => expectEq "the completion transform parses" (repr e).pretty "an ite of an ite"
  | .error e => expectEq "the completion transform parses" e ""
  expectEq "* binds tighter than +" (parseExpr "1 + 2 * 3").toOption
    (some (.bin .add (i 1) (.bin .mul (i 2) (i 3))))
  expectEq "- is left associative" (parseExpr "5 - 2 - 1").toOption
    (some (.bin .sub (.bin .sub (i 5) (i 2)) (i 1)))
  expectEq "and, ==, not" (parseExpr "a == b and not c").toOption
    (some (.bin .and (.bin .eq (v "a") (v "b")) (.not (v "c"))))
  expectEq "or is loosest" (parseExpr "a or b and c").toOption
    (some (.bin .or (v "a") (.bin .and (v "b") (v "c"))))
  expectEq "field access binds tightest" (parseExpr "not in.x.y").toOption
    (some (.not (.field (.field (v "in") "x") "y")))
  expectEq "fold" (parseExpr "fold(xs, 0, acc, x => acc + x)").toOption
    (some (.fold (v "xs") (i 0) "acc" "x" (.bin .add (v "acc") (v "x"))))
  expectEq "filter" (parseExpr "filter(xs, x => 1 < x)").toOption
    (some (.listOp .filter (v "xs") "x" (.bin .lt (i 1) (v "x"))))
  expectEq "length" (parseExpr "length(xs)").toOption (some (.length (v "xs")))
  expectEq "match, with a bound arm" (parseExpr "match r { none => 0 some x => x }").toOption
    (some (.matchOn (v "r") (.cons "none" "_" (i 0) (.cons "some" "x" (v "x") .nil))))
  expectEq "a match arm whose body is a bare tag" (parseExpr "match r { none => Wait some x => Done }").toOption
    (some (.matchOn (v "r") (.cons "none" "_" (.tag "Wait" (.record .nil))
      (.cons "some" "x" (.tag "Done" (.record .nil)) .nil))))
  expectEq "some takes its payload in brackets" (parseExpr "some(1)").toOption (some (.tag "some" (i 1)))
  expectEq "let" (parseExpr "let x = 2 in x * x").toOption
    (some (.letIn "x" (i 2) (.bin .mul (v "x") (v "x"))))
  expectEq "a list literal" (parseExpr "[1, 2]").toOption (some (.listLit (.cons (i 1) (.cons (i 2) .nil))))
  expectEq "an empty list" (parseExpr "[]").toOption (some (.listLit .nil))
  expectEq "a negative number" (parseExpr "-3").toOption (some (i (-3)))
  expectEq "true and false" (parseExpr "true or false").toOption
    (some (.bin .or (.lit (.bool true)) (.lit (.bool false))))
  expectEq "text keeps quotes, backslashes and accents" (parseExpr "\"a \\\"quoted\\\" \\\\ é\"").toOption
    (some (.lit (.text "a \"quoted\" \\ é")))
  expectEq "brackets" (parseExpr "(1 + 2) * 3").toOption
    (some (.bin .mul (.bin .add (i 1) (i 2)) (i 3)))
  expectError "an unfinished expression says where" (parseExpr "1 +") ["line 1", "column 4"]
  expectError "the second line is counted" (parseExpr "1 +\n  * 2") ["line 2", "column 3"]
  expectError "text that never closes" (parseExpr "\"abc") ["line 1"]
  expectError "leftover text is refused" (parseExpr "1 2") ["line 1", "column 3"]
  expectError "an empty expression" (parseExpr "") ["line 1"]

end Tests.Parse
