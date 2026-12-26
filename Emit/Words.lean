/-! Names as words: a name of the flow language in the case a language wants, and names that don't collide. -/
namespace Emit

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

/-- Each wanted name, or that with a number after it where an earlier one took it. -/
def distinct (wanted : List String) (taken : List String := []) : List String :=
  (wanted.foldl (fun (acc : List String × List String) w =>
    let pick := (([w] ++ (List.range 1000).map (fun i => s!"{w}_{i + 2}")).find? (fun c => !acc.2.contains c)).getD w
    (acc.1 ++ [pick], pick :: acc.2)) ([], taken)).1

end Emit
