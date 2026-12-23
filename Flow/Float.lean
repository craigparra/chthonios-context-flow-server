import Lean.Data.Json
/-!
Floats, as bits. The language carries a float and compares it, and computes nothing with it, so that every target
language gives the same answer. Only reading and writing JSON look inside the bits, and they use Lean's own `Float`
to find the float nearest a number as written.
-/
namespace Flow.FloatBits

/-- The widths of the exponent and the fraction. -/
def widths (double : Bool) : Nat × Nat := if double then (11, 52) else (8, 23)

def signBit (double : Bool) : Nat := if double then 9223372036854775808 else 2147483648
def infinity (double : Bool) : Nat := if double then 9218868437227405312 else 2139095040
/-- The quiet NaN that `"NaN"` reads as. -/
def nan (double : Bool) : Nat := if double then 9221120237041090560 else 2143289344

/-- A finite float as `mantissa × 2 ^ exponent`, without its sign. Nothing for an infinity or a NaN. -/
def decode (double : Bool) (bits : Nat) : Option (Nat × Int) :=
  let (eb, fb) := widths double
  let e := (bits / 2 ^ fb) % 2 ^ eb
  let f := bits % 2 ^ fb
  if e = 2 ^ eb - 1 then none
  else if e = 0 then some (f, -((2 ^ (eb - 1) - 2 + fb : Nat) : Int))
  else some (f + 2 ^ fb, (e : Int) - ((2 ^ (eb - 1) - 1 + fb : Nat) : Int))

/-- The bits of the float nearest `mantissa × 10 ^ exponent`. -/
def nearest (double : Bool) (mantissa : Nat) (exponent : Int) : Nat :=
  let neg := exponent < 0
  let e := exponent.natAbs
  if double then (Float.ofScientific mantissa neg e).toBits.toNat
  else (Float32.ofScientific mantissa neg e).toBits.toNat

def roundHalfEven (p q : Nat) : Nat :=
  let d := p / q
  let r := p % q
  if 2 * r < q then d else if q < 2 * r then d + 1 else if d % 2 = 0 then d else d + 1

/-- `num / den` divided by `10 ^ k`, to the nearest whole number. -/
def scaled (num den : Nat) (k : Int) : Nat :=
  if k < 0 then roundHalfEven (num * 10 ^ k.natAbs) den else roundHalfEven num (den * 10 ^ k.natAbs)

/-- `d` and `k` with `num / den` nearest `d × 10 ^ k`, where `d` has `n` digits. -/
def digitsAt (num den n : Nat) : Nat × Int := Id.run do
  let lg : Int := (Nat.log2 num : Int) - (Nat.log2 den : Int)
  let mut k : Int := Int.fdiv (lg * 30103) 100000 + 1 - (n : Int)
  let mut d := scaled num den k
  for _ in [0:6] do
    if 10 ^ n ≤ d then
      k := k + 1
      d := scaled num den k
    else if d < 10 ^ (n - 1) then
      k := k - 1
      d := scaled num den k
  return (d, k)

/-- The shortest `d × 10 ^ k` that reads back to these bits. The float is finite, above zero, and without its sign. -/
def shortest (double : Bool) (bits mantissa : Nat) (exponent : Int) : Nat × Int := Id.run do
  let num := if exponent < 0 then mantissa else mantissa * 2 ^ exponent.natAbs
  let den := if exponent < 0 then 2 ^ exponent.natAbs else 1
  let most := if double then 17 else 9
  for n in [1:most] do
    let (d, k) := digitsAt num den n
    if nearest double d k == bits then return (d, k)
  return digitsAt num den most

end Flow.FloatBits
