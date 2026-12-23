/-!
Text, as a list of Unicode code points. The operations are defined here on lists of characters, by plain recursion,
so that facts about them can be proved (`Flow/Theorems/Text.lean`). Lean's own `String.splitOn` has no such facts.
-/
namespace Flow.Text

/-- The pieces of `s` between each `d`, where `d` isn't empty. `skip` characters are passed over first: they are the
rest of a delimiter that was just matched. -/
def splitGo (d : List Char) : Nat → List Char → List (List Char)
  | _, [] => [[]]
  | skip + 1, _ :: cs => splitGo d skip cs
  | 0, c :: cs =>
    if d.isPrefixOf (c :: cs) then [] :: splitGo d (d.length - 1) cs
    else
      match splitGo d 0 cs with
      | p :: ps => (c :: p) :: ps
      | [] => [[c]]

/-- The pieces between each `d`, empty ones too. An empty `d` gives the text whole. -/
def splitL (s d : List Char) : List (List Char) := if d = [] then [s] else splitGo d 0 s

def joinL (d : List Char) : List (List Char) → List Char
  | [] => []
  | [p] => p
  | p :: q :: rest => p ++ d ++ joinL d (q :: rest)

def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

def trimL (s : List Char) : List Char := ((s.dropWhile isSpace).reverse.dropWhile isSpace).reverse

def containsL : List Char → List Char → Bool
  | [], part => part.isEmpty
  | c :: cs, part => part.isPrefixOf (c :: cs) || containsL cs part

/-- Where `part` first starts in the text, counting code points from `at`. -/
def indexL (part : List Char) : Nat → List Char → Option Nat
  | n, [] => if part.isEmpty then some n else none
  | n, c :: cs => if part.isPrefixOf (c :: cs) then some n else indexL part (n + 1) cs

def upperC (c : Char) : Char := if 'a' ≤ c ∧ c ≤ 'z' then Char.ofNat (c.toNat - 32) else c
def lowerC (c : Char) : Char := if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- The number the digits spell, most significant first, or nothing when one isn't `0` to `9`. -/
def digits : Nat → List Char → Option Nat
  | n, [] => some n
  | n, c :: cs => if '0' ≤ c ∧ c ≤ '9' then digits (n * 10 + (c.toNat - 48)) cs else none

def parseIntL : List Char → Option Int
  | [] => none
  | ['-'] => none
  | '-' :: cs => (digits 0 cs).map (fun n => -(n : Int))
  | cs => (digits 0 cs).map (fun n => (n : Int))

/-- An index brought into `0 … n`. -/
def clamp (i : Int) (n : Nat) : Nat := if i < 0 then 0 else min i.toNat n

end Flow.Text

namespace Flow

def Text.size (s : String) : Int := s.length
def Text.split (s d : String) : List String := (Text.splitL s.toList d.toList).map String.ofList
def Text.join (parts : List String) (d : String) : String := String.ofList (Text.joinL d.toList (parts.map String.toList))
def Text.trim (s : String) : String := String.ofList (Text.trimL s.toList)
def Text.contains (s part : String) : Bool := Text.containsL s.toList part.toList
def Text.startsWith (s part : String) : Bool := part.toList.isPrefixOf s.toList
def Text.endsWith (s part : String) : Bool := part.toList.isSuffixOf s.toList
/-- Every `from`, left to right and without overlap, becomes `to`. An empty `from` changes nothing. -/
def Text.replace (s «from» to : String) : String := if «from» = "" then s else Text.join (Text.split s «from») to
/-- Code points `from` up to and not including `to`, each brought into the text. -/
def Text.slice (s : String) («from» to : Int) : String :=
  let cs := s.toList
  let a := Text.clamp «from» cs.length
  let b := Text.clamp to cs.length
  String.ofList ((cs.take b).drop a)
def Text.indexOf (s part : String) : Option Int := (Text.indexL part.toList 0 s.toList).map (fun n => (n : Int))
def Text.chars (s : String) : List String := s.toList.map (fun c => String.ofList [c])
def Text.upper (s : String) : String := String.ofList (s.toList.map Text.upperC)
def Text.lower (s : String) : String := String.ofList (s.toList.map Text.lowerC)
def Text.parseInt (s : String) : Option Int := Text.parseIntL s.toList

end Flow
