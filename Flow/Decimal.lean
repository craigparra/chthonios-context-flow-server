import Flow.Text
/-!
Exact decimals. A decimal is a whole number, `unscaled`, and a `scale`: the number is `unscaled / 10 ^ scale`, so
`12.50` is 1250 at scale 2. Nothing here rounds unless it is told how.
-/
namespace Flow

/-- How `round` and `divide` choose between the two nearest numbers. -/
inductive Rounding where
  | halfEven | halfUp | down | up | floor | ceiling
  deriving DecidableEq, Repr

def Rounding.all : List Rounding := [.halfEven, .halfUp, .down, .up, .floor, .ceiling]

def Rounding.name : Rounding → String
  | .halfEven => "HalfEven" | .halfUp => "HalfUp" | .down => "Down" | .up => "Up"
  | .floor => "Floor" | .ceiling => "Ceiling"

def Rounding.ofName? (n : String) : Option Rounding :=
  if n = "HalfEven" then some .halfEven else if n = "HalfUp" then some .halfUp
  else if n = "Down" then some .down else if n = "Up" then some .up
  else if n = "Floor" then some .floor else if n = "Ceiling" then some .ceiling else none

namespace Decimal

def pow10 (n : Nat) : Int := (10 : Int) ^ n

/-- Both numbers at the larger scale. -/
def align (a b : Int × Nat) : Int × Int × Nat :=
  let s := max a.2 b.2
  (a.1 * pow10 (s - a.2), b.1 * pow10 (s - b.2), s)

def add (a b : Int × Nat) : Int × Nat := let (x, y, s) := align a b; (x + y, s)
def sub (a b : Int × Nat) : Int × Nat := let (x, y, s) := align a b; (x - y, s)
def mul (a b : Int × Nat) : Int × Nat := (a.1 * b.1, a.2 + b.2)
def le (a b : Int × Nat) : Bool := let (x, y, _) := align a b; decide (x ≤ y)
def lt (a b : Int × Nat) : Bool := let (x, y, _) := align a b; decide (x < y)

/-- `num / den` as a whole number, rounded as `m` says. `den` isn't zero.
`Down` is toward zero and `Up` away from it. `HalfUp` sends a tie away from zero, and `HalfEven` to the even one. -/
def roundDiv (num den : Int) (m : Rounding) : Int :=
  let n := if den < 0 then -num else num
  let d := if den < 0 then -den else den
  let q := Int.fdiv n d
  let r := Int.fmod n d
  if r = 0 then q
  else
    match m with
    | .floor => q
    | .ceiling => q + 1
    | .down => if n < 0 then q + 1 else q
    | .up => if n < 0 then q else q + 1
    | .halfUp => if 2 * r < d then q else if d < 2 * r then q + 1 else if n < 0 then q else q + 1
    | .halfEven => if 2 * r < d then q else if d < 2 * r then q + 1 else if q % 2 = 0 then q else q + 1

/-- The number at `scale` places. A negative `scale` is 0. A larger scale adds zeros. -/
def round (a : Int × Nat) (scale : Int) (m : Rounding) : Int × Nat :=
  let s := scale.toNat
  if a.2 ≤ s then (a.1 * pow10 (s - a.2), s) else (roundDiv a.1 (pow10 (a.2 - s)) m, s)

/-- `a / b` at `scale` places, or nothing when `b` is zero. -/
def divide (a b : Int × Nat) (scale : Int) (m : Rounding) : Option (Int × Nat) :=
  if b.1 = 0 then none
  else
    let s := scale.toNat
    some (roundDiv (a.1 * pow10 (b.2 + s)) (b.1 * pow10 a.2) m, s)

/-- `-`, the digits, and when the scale isn't zero a point and exactly `scale` digits. -/
def toText (a : Int × Nat) : String :=
  let ds := (toString a.1.natAbs).toList
  let ds := List.replicate (a.2 + 1 - ds.length) '0' ++ ds
  let whole := ds.take (ds.length - a.2)
  let frac := ds.drop (ds.length - a.2)
  String.ofList ((if a.1 < 0 then ['-'] else []) ++ whole ++ (if a.2 = 0 then [] else '.' :: frac))

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Reads what `toText` writes, and nothing else: no `+`, no exponent, no leading zero but a lone `0`, a digit on
each side of a point, and no negative zero. -/
def parseL (cs : List Char) : Option (Int × Nat) :=
  let neg := cs.head? == some '-'
  let body := if neg then cs.drop 1 else cs
  let whole := body.takeWhile isDigit
  let rest := body.drop whole.length
  if whole.isEmpty then none
  else if 1 < whole.length && whole.head? == some '0' then none
  else
    let frac? : Option (List Char) :=
      match rest with
      | [] => some []
      | '.' :: f => if f.isEmpty || !f.all isDigit then none else some f
      | _ => none
    match frac? with
    | none => none
    | some f =>
      match Text.digits 0 (whole ++ f) with
      | none => none
      | some n => if neg && n == 0 then none else some (if neg then -(n : Int) else (n : Int), f.length)

def parse (t : String) : Option (Int × Nat) := parseL t.toList

end Decimal
end Flow
