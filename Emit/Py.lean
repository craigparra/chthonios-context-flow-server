/-! Python text: literals, names Python keeps for itself, and indentation. -/
namespace Emit

/-- Words Python won't take as a name. -/
def pyKeywords : List String :=
  ["False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del",
   "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal",
   "not", "or", "pass", "raise", "return", "try", "while", "with", "yield", "match", "case", "type", "_"]

/-- Names the generated code uses for itself, which a name from a flow may not take over. -/
def pyBuiltins : List String :=
  ["len", "list", "str", "int", "bool", "all", "any", "sum", "sorted", "range", "isinstance", "dict", "set", "tuple",
   "reversed", "input", "output", "out", "edges", "rest", "self", "dataclass", "annotations", "Any"]

private def hexDigits : List Char := "0123456789abcdef".toList

private def hexOf (n width : Nat) : String :=
  String.ofList ((List.range width).map (fun i => hexDigits.getD ((n >>> (4 * (width - 1 - i))) % 16) '0'))

/-- A Python string literal that holds exactly `s`. Everything outside printable ASCII is escaped, so the file is
the same bytes whatever reads it. -/
def pyString (s : String) : String :=
  let one (c : Char) : String :=
    if c == '\\' then "\\\\"
    else if c == '"' then "\\\""
    else if c == '\n' then "\\n"
    else if c == '\t' then "\\t"
    else if c == '\r' then "\\r"
    else if c.toNat ≥ 32 && c.toNat < 127 then String.ofList [c]
    else if c.toNat < 0x10000 then "\\u" ++ hexOf c.toNat 4
    else "\\U" ++ hexOf c.toNat 8
  "\"" ++ String.join (s.toList.map one) ++ "\""

/-- Each line moved in by one level. An empty line stays empty. -/
def indent (lines : List String) : List String := lines.map (fun l => if l.isEmpty then l else "    " ++ l)

/-- The words of a name: split where it isn't a letter or digit, and before a capital that follows a small letter. -/
def nameWords (name : String) : List String :=
  let step (acc : List (List Char)) (c : Char) : List (List Char) :=
    if !(c.isAlphanum) then [] :: acc
    else match acc with
      | [] => [[c]]
      | w :: rest =>
        if c.isUpper && (w.head?.map Char.isLower).getD false then [c] :: w :: rest
        else (c :: w) :: rest
  ((name.toList.foldl step []).map (fun w => String.ofList w.reverse)).reverse.filter (!·.isEmpty)

/-- `split-text` as `split_text`. A name that starts with a digit gets `n` before it. -/
def snake (name : String) : String :=
  let s := "_".intercalate ((nameWords name).map String.toLower)
  if (s.toList.head?.map Char.isDigit).getD true then "n" ++ s else s

/-- `split-text` as `SplitText`. -/
def camel (name : String) : String :=
  let s := String.join ((nameWords name).map String.capitalize)
  if (s.toList.head?.map Char.isDigit).getD true then "N" ++ s else s

/-- The name with `_` after it when Python keeps the word for itself. -/
def safe (name : String) : String := if pyKeywords.contains name then name ++ "_" else name

end Emit
