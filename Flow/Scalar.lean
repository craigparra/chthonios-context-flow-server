import Flow.Syntax
/-!
Which values each scalar type holds, and the values of it that the search tries.

A scalar reuses a shape the language already has where one fits: a sized integer, a date, a time, an instant and a
duration are numbers, and an identifier is text. So a value alone doesn't say which scalar it is. Its type does.
-/
namespace Flow

def isLowerHex (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- The 8-4-4-4-12 form of a UUID, in lower case. -/
def isUuidL : Nat → List Char → Bool
  | 36, [] => true
  | n, c :: cs =>
    (if n == 8 || n == 13 || n == 18 || n == 23 then c == '-' else isLowerHex c) && isUuidL (n + 1) cs
  | _, [] => false

def isUuid (t : String) : Bool := isUuidL 0 t.toList

/-- A UUID as the language holds it, lower case, from one written in either case. -/
def uuidOf (t : String) : Option String :=
  let l := String.ofList (t.toList.map Char.toLower)
  if isUuid l then some l else none

def isSchemeChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '+' || c == '-' || c == '.'

/-- A scheme, which starts with a letter, then a colon, and no ASCII space or control character anywhere. -/
def isUri (t : String) : Bool :=
  let cs := t.toList
  let scheme := cs.takeWhile isSchemeChar
  let rest := cs.drop scheme.length
  (match scheme with
    | c :: _ => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
    | [] => false)
  && rest.head? == some ':' && cs.all (fun c => ' ' < c && c != '\x7f')

/-- The least and the greatest of a scalar that is a number within a range. A date is days from 1970-01-01, in
years 1 to 9999. A time is nanoseconds from midnight. An instant is nanoseconds from 1970-01-01T00:00:00Z, on a day
that is a date. -/
def Scalar.bounds? : Scalar → Option (Int × Int)
  | .date => some (-719162, 2932896)
  | .time => some (0, 86399999999999)
  | .instant => some (-62135596800000000000, 253402300799999999999)
  | s => s.range?

/-- Whether the value is one of the type. -/
def Scalar.holds : Scalar → Value → Bool
  | .decimal, .decimal _ _ => true
  | .float32, .float d b => !d && decide (b < 4294967296)
  | .float64, .float d b => d && decide (b < 18446744073709551616)
  | .bytes, .bytes bs => bs.all (fun b => decide (b < 256))
  | .uuid, .text t => isUuid t
  | .uri, .text t => isUri t
  | .duration, .int _ => true
  | s, .int i =>
    match s.bounds? with
    | some (lo, hi) => decide (lo ≤ i) && decide (i ≤ hi)
    | none => false
  | _, _ => false

/-- What a value of the type is in Lean. -/
@[reducible] def Scalar.Rep : Scalar → Type
  | .decimal => Int × Nat
  | .float32 => Nat | .float64 => Nat
  | .bytes => List Nat
  | .uuid => String | .uri => String
  | .int8 => Int
  | .int16 => Int
  | .int32 => Int
  | .int64 => Int
  | .uint8 => Int
  | .uint16 => Int
  | .uint32 => Int
  | .uint64 => Int
  | .date => Int
  | .time => Int
  | .instant => Int
  | .duration => Int

/-- The value, whether or not the type holds it. -/
def Scalar.raw : (s : Scalar) → s.Rep → Value
  | .decimal, (u, scale) => .decimal u scale
  | .float32, b => .float false b | .float64, b => .float true b
  | .bytes, bs => .bytes bs
  | .uuid, t => .text t | .uri, t => .text t
  | .int8, i => .int i
  | .int16, i => .int i
  | .int32, i => .int i
  | .int64, i => .int i
  | .uint8, i => .int i
  | .uint16, i => .int i
  | .uint32, i => .int i
  | .uint64, i => .int i
  | .date, i => .int i
  | .time, i => .int i
  | .instant, i => .int i
  | .duration, i => .int i

def Scalar.read : (s : Scalar) → Value → Option s.Rep
  | .decimal, .decimal u scale => some (u, scale)
  | .float32, .float _ b => some b | .float64, .float _ b => some b
  | .bytes, .bytes bs => some bs
  | .uuid, .text t => some t | .uri, .text t => some t
  | .int8, .int i => some i
  | .int16, .int i => some i
  | .int32, .int i => some i
  | .int64, .int i => some i
  | .uint8, .int i => some i
  | .uint16, .int i => some i
  | .uint32, .int i => some i
  | .uint64, .int i => some i
  | .date, .int i => some i
  | .time, .int i => some i
  | .instant, .int i => some i
  | .duration, .int i => some i
  | _, _ => none

/-- A value every type has, for the one place that must give a value: see `Scalar.put`. -/
def Scalar.fallback : Scalar → Value
  | .decimal => .decimal 0 0
  | .float32 => .float false 0 | .float64 => .float true 0
  | .bytes => .bytes []
  | .uuid => .text "00000000-0000-0000-0000-000000000000"
  | .uri => .text "about:blank"
  | _ => .int 0

/-- The value as one of its type. An operation's function is written to give only values the type holds, and then
this is `raw`. Were one to give another, this gives the type's fallback, so that an operation's result has its type
by construction and needs no proof of its own. The tests hold each operation to never needing it. -/
def Scalar.put (s : Scalar) (x : s.Rep) : Value :=
  if s.holds (s.raw x) then s.raw x else s.fallback

/-- Whether `<` and `<=` compare two values of the type. A sized integer is compared as an `Int`, with `to_int`. -/
def Scalar.ordered : Scalar → Bool
  | .decimal | .float32 | .float64 | .date | .time | .instant | .duration => true
  | _ => false

/-- A float's place in the total order of IEEE 754: negative NaN, negative infinity, the negative numbers, -0, +0,
the positive numbers, infinity, NaN. -/
def floatKey (double : Bool) (bits : Nat) : Int :=
  let sign : Nat := if double then 9223372036854775808 else 2147483648
  if bits < sign then (bits : Int) else -((bits - sign : Nat) : Int) - 1

/-! ## The order of keys -/

/-- The order of a map's keys and a set's elements: whole numbers as numbers, text by code point. Values of two
shapes, or of any other, aren't in order. -/
def keyLt : Value → Value → Bool
  | .int a, .int b => decide (a < b)
  | .text a, .text b => decide (a < b)
  | _, _ => false

/-- What an element is ordered by: an entry's key, or the element itself. -/
def entryKey : Value → Value
  | .record (.cons _ k _) => k
  | v => v

def entryValue : Value → Value
  | .record (.cons _ _ (.cons _ v _)) => v
  | v => v

/-- Whether each element's key is below the next one's. Then no key is there twice. -/
def ascending : List Value → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => keyLt (entryKey a) (entryKey b) && ascending (b :: rest)

/-- Whether `x` is below the first of the list, if it has one. -/
def belowFirst (x : Value) : List Value → Bool
  | [] => true
  | z :: _ => keyLt (entryKey x) (entryKey z)

/-- Puts `x` in its place among elements in order. An element with the same key gives way to it. Keys of one type
are either in order or the same, so the last line is never reached for a map or a set. -/
def insertK (x : Value) : List Value → List Value
  | [] => [x]
  | y :: ys =>
    if keyLt (entryKey x) (entryKey y) then x :: y :: ys
    else if keyLt (entryKey y) (entryKey x) then y :: insertK x ys
    else if belowFirst x ys then x :: ys
    else y :: ys

/-- Each of `xs` put in its place among `acc`, the first of them first. -/
def insertAll (xs acc : List Value) : List Value := xs.foldl (fun acc x => insertK x acc) acc

/-- The values the search tries: the edges first, then small ones out to `size`. Each is a value of the type. -/
def Scalar.samples (s : Scalar) (size : Nat) : List Value :=
  let edges : List Value :=
    match s.bounds? with
    | some (lo, hi) =>
      [.int 0, .int 1, .int (-1), .int lo, .int hi] ++
        -- Two leap days, and one day before the epoch in nanoseconds.
        (if s == .date then [.int 19782, .int 11016] else if s == .instant then [.int (-86400000000000)] else [])
    | none =>
      match s with
      | .decimal => [.decimal 0 0, .decimal 1 0, .decimal (-1) 0, .decimal 5 1, .decimal (-5) 1, .decimal 250 2,
          .decimal 1 2, .decimal 0 2]
      | .float64 => [.float true 0, .float true 9223372036854775808, .float true 4607182418800017408,
          .float true 13830554455654793216, .float true 9218868437227405312, .float true 18442240474082181120,
          .float true 9221120237041090560, .float true 1, .float true 9218868437227405311,
          .float true 4609434218613702656]
      | .float32 => [.float false 0, .float false 2147483648, .float false 1065353216, .float false 3212836864,
          .float false 2139095040, .float false 4286578688, .float false 2143289344, .float false 1,
          .float false 2139095039, .float false 1069547520]
      | .bytes => [.bytes [], .bytes [0], .bytes [255], .bytes [0, 1, 2], .bytes [255, 255]]
      | .duration => [.int 0, .int 1, .int (-1), .int 1000000000, .int (-1000000000), .int 86400000000000]
      | .uuid => [.text "00000000-0000-0000-0000-000000000000", .text "123e4567-e89b-12d3-a456-426614174000",
          .text "ffffffff-ffff-ffff-ffff-ffffffffffff"]
      | .uri => [.text "about:blank", .text "https://example.org/a", .text "urn:x:1"]
      | _ => []
  let small : List Value :=
    match s.bounds? with
    | some _ => (List.range size).flatMap (fun (i : Nat) => [Value.int ((i : Int) + 2), Value.int (-((i : Int) + 2))])
    | none =>
      match s with
      | .decimal => (List.range size).flatMap (fun (i : Nat) =>
          [Value.decimal ((i : Int) + 2) 0, Value.decimal (-((i : Int) + 2)) 1, Value.decimal ((i : Int) * 25 + 15) 2])
      | .bytes => (List.range size).map (fun (i : Nat) => Value.bytes (List.range (i + 2)))
      | .duration => (List.range size).flatMap (fun (i : Nat) => [Value.int ((i : Int) + 2), Value.int (-((i : Int) + 2))])
      | _ => []
  ((edges ++ small).filter s.holds).eraseDups

end Flow
