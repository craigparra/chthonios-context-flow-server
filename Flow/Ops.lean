import Flow.Syntax
import Flow.Text
import Flow.Scalar
import Flow.Decimal
import Flow.Bytes
import Flow.Calendar
import Flow.JsonText
/-!
The built-in operations. Each is a row here: its name, what it takes and gives, and what it computes.

Every operation is total. One that can fail gives an optional, so a well-typed call always has a value
(`Flow.Op.sound`).

Most operations take and give values of a few plain types. Such an operation is a `Mono`: its argument types, its
result type, and a Lean function between them. Its typing, its evaluation and its soundness then follow from the
shape, with nothing to prove for the operation itself. An operation that works on any element type, such as
`default`, is written out.
-/
namespace Flow

/-- The plain types an operation's arguments and result may have. -/
inductive Base where
  | int | text | bool
  /-- Any JSON, as compact text. -/
  | json
  /-- How to round: the union `Rounding`. -/
  | rounding
  | scalar (s : Scalar)
  | list (b : Base)
  | opt (b : Base)
  deriving DecidableEq, Repr

def Base.ty : Base → Ty
  | .int => .int | .text => .text | .bool => .bool | .json => .opaque
  | .rounding => Ty.rounding
  | .scalar s => .scalar s
  | .list b => .list b.ty
  | .opt b => Ty.opt b.ty

/-- What a value of the type is in Lean. -/
@[reducible] def Base.T : Base → Type
  | .int => Int | .text => String | .bool => Bool | .json => String
  | .rounding => Rounding
  | .scalar s => s.Rep
  | .list b => List b.T
  | .opt b => Option b.T

def textsOf : Values → Option (List String)
  | .nil => some []
  | .cons (.text s) rest => (textsOf rest).map (s :: ·)
  | .cons _ _ => none

def intsOf : Values → Option (List Int)
  | .nil => some []
  | .cons (.int i) rest => (intsOf rest).map (i :: ·)
  | .cons _ _ => none

/-- Each value read with `get`, or nothing if one can't be. -/
def getAll {α : Type} (get : Value → Option α) : Values → Option (List α)
  | .nil => some []
  | .cons v rest =>
    match get v, getAll get rest with
    | some x, some xs => some (x :: xs)
    | _, _ => none

def putAll {α : Type} (put : α → Value) : List α → Values
  | [] => .nil
  | x :: rest => .cons (put x) (putAll put rest)

def Base.put : (b : Base) → b.T → Value
  | .int, i => .int i
  | .text, s => .text s
  | .bool, x => .bool x
  | .json, j => .opaque j
  | .rounding, m => .tag m.name Value.unit
  | .scalar s, x => s.put x
  | .list b, l => .list (putAll (Base.put b) l)
  | .opt _, none => Value.none
  | .opt b, some x => Value.some (Base.put b x)

def Base.get : (b : Base) → Value → Option b.T
  | .int, .int i => some i
  | .text, .text s => some s
  | .bool, .bool x => some x
  | .json, .opaque j => some j
  | .rounding, .tag n _ => Rounding.ofName? n
  | .scalar s, v => if s.holds v then s.read v else none
  | .list b, .list vs => getAll (Base.get b) vs
  | .opt b, .tag n p => if n = "none" then some none else (Base.get b p).map some
  | _, _ => none

/-- A Lean function from the argument types to the result type. -/
@[reducible] def Fn : List Base → Base → Type
  | [], r => r.T
  | a :: rest, r => a.T → Fn rest r

structure Mono where
  args : List Base
  res : Base
  f : Fn args res

def applyFn : (args : List Base) → (res : Base) → Fn args res → List Value → Option Value
  | [], r, f, [] => some (r.put f)
  | a :: rest, r, f, v :: vs =>
    match a.get v with
    | some x => applyFn rest r (f x) vs
    | none => none
  | _, _, _, _ => none

def Op.name : Op → String
  | .default => "default"
  | .size => "size"
  | .split => "split"
  | .join => "join"
  | .trim => "trim"
  | .contains => "contains"
  | .startsWith => "starts_with"
  | .endsWith => "ends_with"
  | .replace => "replace"
  | .slice => "slice"
  | .indexOf => "index_of"
  | .chars => "chars"
  | .upper => "upper"
  | .lower => "lower"
  | .toText => "to_text"
  | .parseInt => "parse_int"
  | .get => "get"
  | .first => "first"
  | .last => "last"
  | .take => "take"
  | .drop => "drop"
  | .reverse => "reverse"
  | .sort => "sort"
  | .range => "range"
  | .sum => "sum"
  | .flatten => "flatten"
  | .distinct => "distinct"
  | .addDays => "add_days"
  | .daysBetween => "days_between"
  | .year => "year"
  | .month => "month"
  | .day => "day"
  | .weekday => "weekday"
  | .hour => "hour"
  | .minute => "minute"
  | .second => "second"
  | .nanosecond => "nanosecond"
  | .dateOf => "date_of"
  | .timeOf => "time_of"
  | .instant => "instant"
  | .addDuration => "add_duration"
  | .seconds => "seconds"
  | .nanoseconds => "nanoseconds"
  | .toSeconds => "to_seconds"
  | .toNanoseconds => "to_nanoseconds"
  | .parseDate => "parse_date"
  | .parseTime => "parse_time"
  | .parseInstant => "parse_instant"
  | .parseDuration => "parse_duration"
  | .dateToText => "date_to_text"
  | .timeToText => "time_to_text"
  | .instantToText => "instant_to_text"
  | .durationToText => "duration_to_text"
  | .lookup => "lookup"
  | .hasKey => "has_key"
  | .put => "put"
  | .remove => "remove"
  | .keys => "keys"
  | .values => "values"
  | .entries => "entries"
  | .toMap => "to_map"
  | .has => "has"
  | .add => "add"
  | .union => "union"
  | .intersect => "intersect"
  | .toList => "to_list"
  | .toSet => "to_set"
  | .jsonAt => "at"
  | .asText => "as_text"
  | .asInt => "as_int"
  | .asBool => "as_bool"
  | .asList => "as_list"
  | .toJson => "to_json"
  | .zip => "zip"
  | .parseUuid => "parse_uuid"
  | .parseUri => "parse_uri"
  | .toHex => "to_hex"
  | .fromHex => "from_hex"
  | .toBase64 => "to_base64"
  | .fromBase64 => "from_base64"
  | .round => "round"
  | .divide => "divide"
  | .toDecimal => "to_decimal"
  | .parseDecimal => "parse_decimal"
  | .scale => "scale"
  | .div => "div"
  | .mod => "mod"
  | .abs => "abs"
  | .min => "min"
  | .max => "max"
  | .toInt => "to_int"
  | .toInt8 => "to_int8"
  | .toInt16 => "to_int16"
  | .toInt32 => "to_int32"
  | .toInt64 => "to_int64"
  | .toUInt8 => "to_uint8"
  | .toUInt16 => "to_uint16"
  | .toUInt32 => "to_uint32"
  | .toUInt64 => "to_uint64"

def Op.all : List Op := [.default, .size, .split, .join, .trim, .contains, .startsWith, .endsWith, .replace, .slice, .indexOf, .chars, .upper, .lower, .toText, .parseInt, .get, .first, .last, .take, .drop, .reverse, .sort, .range, .sum, .flatten, .distinct,
  .addDays, .daysBetween, .year, .month, .day, .weekday, .hour, .minute, .second, .nanosecond, .dateOf, .timeOf, .instant,
  .addDuration, .seconds, .nanoseconds, .toSeconds, .toNanoseconds, .parseDate, .parseTime, .parseInstant, .parseDuration, .dateToText, .timeToText, .instantToText, .durationToText,
  .lookup, .hasKey, .put, .remove, .keys, .values, .entries, .toMap, .has, .add, .union, .intersect, .toList, .toSet,
  .jsonAt, .asText, .asInt, .asBool, .asList, .toJson, .zip,
  .parseUuid, .parseUri,
  .toHex, .fromHex, .toBase64, .fromBase64,
  .round, .divide, .toDecimal, .parseDecimal, .scale,
  .div, .mod, .abs, .min, .max, .toInt, .toInt8, .toInt16, .toInt32, .toInt64, .toUInt8, .toUInt16, .toUInt32, .toUInt64]

def Op.ofName? (name : String) : Option Op := Op.all.find? (fun op => op.name == name)

/-- The operation as a function of plain types, when it is one. -/
def Op.mono? : Op → Option Mono
  | .split => some ⟨[.text, .text], .list .text, Text.split⟩
  | .join => some ⟨[.list .text, .text], .text, Text.join⟩
  | .trim => some ⟨[.text], .text, Text.trim⟩
  | .startsWith => some ⟨[.text, .text], .bool, Text.startsWith⟩
  | .endsWith => some ⟨[.text, .text], .bool, Text.endsWith⟩
  | .replace => some ⟨[.text, .text, .text], .text, Text.replace⟩
  | .chars => some ⟨[.text], .list .text, Text.chars⟩
  | .upper => some ⟨[.text], .text, Text.upper⟩
  | .lower => some ⟨[.text], .text, Text.lower⟩
  | .parseInt => some ⟨[.text], .opt .int, Text.parseInt⟩
  | .range => some ⟨[.int, .int], .list .int, fun a b => (List.range (b - a).toNat).map (fun (k : Nat) => a + (k : Int))⟩
  | .sum => some ⟨[.list .int], .int, fun l => l.foldl (· + ·) 0⟩
  | .addDays => some ⟨[.scalar .date, .int], .opt (.scalar .date), fun d n => if Scalar.holds .date (.int (d + n)) then some (d + n) else none⟩
  | .daysBetween => some ⟨[.scalar .date, .scalar .date], .int, fun a b => b - a⟩
  | .year => some ⟨[.scalar .date], .int, Calendar.year⟩
  | .month => some ⟨[.scalar .date], .int, Calendar.month⟩
  | .day => some ⟨[.scalar .date], .int, Calendar.day⟩
  | .weekday => some ⟨[.scalar .date], .int, Calendar.weekday⟩
  | .hour => some ⟨[.scalar .time], .int, Calendar.hour⟩
  | .minute => some ⟨[.scalar .time], .int, Calendar.minute⟩
  | .second => some ⟨[.scalar .time], .int, Calendar.second⟩
  | .nanosecond => some ⟨[.scalar .time], .int, Calendar.nanosecond⟩
  | .dateOf => some ⟨[.scalar .instant], .scalar .date, Calendar.dateOf⟩
  | .timeOf => some ⟨[.scalar .instant], .scalar .time, Calendar.timeOf⟩
  | .instant => some ⟨[.scalar .date, .scalar .time], .scalar .instant, Calendar.instantOf⟩
  | .addDuration => some ⟨[.scalar .instant, .scalar .duration], .opt (.scalar .instant),
      fun i d => if Scalar.holds .instant (.int (i + d)) then some (i + d) else none⟩
  | .seconds => some ⟨[.int], .scalar .duration, fun n => n * Calendar.nanosPerSecond⟩
  | .nanoseconds => some ⟨[.int], .scalar .duration, fun n => n⟩
  | .toSeconds => some ⟨[.scalar .duration], .int, fun d => d / Calendar.nanosPerSecond⟩
  | .toNanoseconds => some ⟨[.scalar .duration], .int, fun d => d⟩
  | .parseDate => some ⟨[.text], .opt (.scalar .date), Calendar.parseDate⟩
  | .parseTime => some ⟨[.text], .opt (.scalar .time), Calendar.parseTime⟩
  | .parseInstant => some ⟨[.text], .opt (.scalar .instant),
      fun t => (Calendar.parseInstant t).filter (fun i => Scalar.holds .instant (.int i))⟩
  | .parseDuration => some ⟨[.text], .opt (.scalar .duration), Calendar.parseDuration⟩
  | .dateToText => some ⟨[.scalar .date], .text, Calendar.dateText⟩
  | .timeToText => some ⟨[.scalar .time], .text, Calendar.timeText⟩
  | .instantToText => some ⟨[.scalar .instant], .text, Calendar.instantText⟩
  | .durationToText => some ⟨[.scalar .duration], .text, Calendar.durationText⟩
  | .jsonAt => some ⟨[.json, .int], .opt .json, JsonText.item⟩
  | .asText => some ⟨[.json], .opt .text, JsonText.asText⟩
  | .asInt => some ⟨[.json], .opt .int, JsonText.asInt⟩
  | .asBool => some ⟨[.json], .opt .bool, JsonText.asBool⟩
  | .asList => some ⟨[.json], .opt (.list .json), JsonText.asList⟩
  | .toJson => some ⟨[.text], .opt .json, JsonText.ofText⟩
  | .parseUuid => some ⟨[.text], .opt (.scalar .uuid), uuidOf⟩
  | .parseUri => some ⟨[.text], .opt (.scalar .uri), fun t => if isUri t then some t else none⟩
  | .toHex => some ⟨[.scalar .bytes], .text, Bytes.toHex⟩
  | .fromHex => some ⟨[.text], .opt (.scalar .bytes), Bytes.fromHex⟩
  | .toBase64 => some ⟨[.scalar .bytes], .text, Bytes.toBase64⟩
  | .fromBase64 => some ⟨[.text], .opt (.scalar .bytes), Bytes.fromBase64⟩
  | .round => some ⟨[.scalar .decimal, .int, .rounding], .scalar .decimal, Decimal.round⟩
  | .divide => some ⟨[.scalar .decimal, .scalar .decimal, .int, .rounding], .opt (.scalar .decimal), Decimal.divide⟩
  | .toDecimal => some ⟨[.int], .scalar .decimal, fun i => (i, 0)⟩
  | .parseDecimal => some ⟨[.text], .opt (.scalar .decimal), Decimal.parse⟩
  | .scale => some ⟨[.scalar .decimal], .int, fun d => (d.2 : Int)⟩
  | .div => some ⟨[.int, .int], .opt .int, fun a b => if b = 0 then none else some (Int.fdiv a b)⟩
  | .mod => some ⟨[.int, .int], .opt .int, fun a b => if b = 0 then none else some (Int.fmod a b)⟩
  | .abs => some ⟨[.int], .int, fun a => (a.natAbs : Int)⟩
  | .min => some ⟨[.int, .int], .int, fun a b => if a ≤ b then a else b⟩
  | .max => some ⟨[.int, .int], .int, fun a b => if a ≤ b then b else a⟩
  | .toInt8 => some ⟨[.int], .opt (.scalar .int8), fun i => if Scalar.holds .int8 (.int i) then some i else none⟩
  | .toInt16 => some ⟨[.int], .opt (.scalar .int16), fun i => if Scalar.holds .int16 (.int i) then some i else none⟩
  | .toInt32 => some ⟨[.int], .opt (.scalar .int32), fun i => if Scalar.holds .int32 (.int i) then some i else none⟩
  | .toInt64 => some ⟨[.int], .opt (.scalar .int64), fun i => if Scalar.holds .int64 (.int i) then some i else none⟩
  | .toUInt8 => some ⟨[.int], .opt (.scalar .uint8), fun i => if Scalar.holds .uint8 (.int i) then some i else none⟩
  | .toUInt16 => some ⟨[.int], .opt (.scalar .uint16), fun i => if Scalar.holds .uint16 (.int i) then some i else none⟩
  | .toUInt32 => some ⟨[.int], .opt (.scalar .uint32), fun i => if Scalar.holds .uint32 (.int i) then some i else none⟩
  | .toUInt64 => some ⟨[.int], .opt (.scalar .uint64), fun i => if Scalar.holds .uint64 (.int i) then some i else none⟩
  | _ => none

/-- An operation on a list of any element type, whose result holds only elements of that list. -/
inductive Gen where
  /-- `(List T)` to `List T`. -/
  | sub (f : List Value → List Value)
  /-- `(List T, Int)` to `List T`. -/
  | subN (f : List Value → Int → List Value)
  /-- `(List T)` to `T?`. -/
  | pick (f : List Value → Option Value)
  /-- `(List T, Int)` to `T?`. -/
  | pickN (f : List Value → Int → Option Value)

/-- Without later copies of an element: the first of each is kept. -/
def distinctL : List Value → List Value
  | [] => []
  | v :: rest => v :: (distinctL rest).filter (fun w => w != v)

/-- The first `n`, `n` being brought into the list. -/
def takeL (l : List Value) (n : Int) : List Value := l.take (Text.clamp n l.length)
/-- All but the first `n`, `n` being brought into the list. -/
def dropL (l : List Value) (n : Int) : List Value := l.drop (Text.clamp n l.length)

def Op.gen? : Op → Option Gen
  | .first => some (.pick List.head?)
  | .last => some (.pick List.getLast?)
  | .take => some (.subN takeL)
  | .drop => some (.subN dropL)
  | .reverse => some (.sub List.reverse)
  | .distinct => some (.sub distinctL)
  | _ => none

def Gen.takes : Gen → String
  | .sub _ | .pick _ => "(List T)"
  | .subN _ | .pickN _ => "(List T, Int)"

def Gen.sig : Gen → List Ty → Option Ty
  | .sub _, [.list t] => some (.list t)
  | .subN _, [.list t, .int] => some (.list t)
  | .pick _, [.list t] => some (Ty.opt t)
  | .pickN _, [.list t, .int] => some (Ty.opt t)
  | _, _ => none

def Gen.expects (g : Gen) (expect : Option Ty) (before : List Ty) : Option Ty :=
  match before with
  | [] =>
    match g with
    | .sub _ | .subN _ => expect
    | .pick _ | .pickN _ => (expect.bind Ty.optOf?).map .list
  | _ => some .int

def optValue : Option Value → Value
  | some v => Value.some v
  | none => Value.none

def Gen.run : Gen → List Value → Option Value
  | .sub f, [.list vs] => some (Value.listOf (f vs.toList))
  | .subN f, [.list vs, .int n] => some (Value.listOf (f vs.toList n))
  | .pick f, [.list vs] => some (optValue (f vs.toList))
  | .pickN f, [.list vs, .int n] => some (optValue (f vs.toList n))
  | _, _ => none

/-- Puts `x` after everything that isn't greater than it, so that equal elements keep their order. -/
def insertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le y x then y :: insertBy le x ys else x :: y :: ys

/-- A stable sort. -/
def sortL {α : Type} (le : α → α → Bool) (l : List α) : List α := l.foldl (fun sorted x => insertBy le x sorted) []

def intLe (a b : Int) : Bool := decide (a ≤ b)
/-- Text in the order of its code points. -/
def textLe (a b : String) : Bool := decide (a ≤ b)

/-- The order `sort` and `sort_by` use: whole numbers as numbers, text by code point, a decimal by its number, a float
in the total order of its bits. Values of two shapes, or of any other, are left as they are. -/
def sortLe : Value → Value → Bool
  | .int a, .int b => decide (a ≤ b)
  | .text a, .text b => decide (a ≤ b)
  | .decimal a s, .decimal b t => Decimal.le (a, s) (b, t)
  | .float d a, .float _ b => decide (floatKey d a ≤ floatKey d b)
  | _, _ => true

/-- The values in the order of their keys, `keys` and `vs` being as long as each other. Equal keys keep their
order. -/
def sortByKeys (keys : Values) (vs : List Value) : List Value :=
  (sortL (fun a b => sortLe a.1 b.1) (keys.toList.zip vs)).map (·.2)

/-- The elements of each list in turn. Stuck if an element isn't a list. -/
def flattenVals : Values → Option (List Value)
  | .nil => some []
  | .cons (.list xs) rest => (flattenVals rest).map (xs.toList ++ ·)
  | .cons _ _ => none

/-- Where `x` first is, counting from `at`. -/
def indexIn (x : Value) : Nat → List Value → Option Int
  | _, [] => none
  | n, v :: rest => if v == x then some (n : Int) else indexIn x (n + 1) rest

/-- What the operation takes, for a fault's message. -/
def Op.takes (op : Op) : String :=
  match op.mono?, op.gen? with
  | some m, _ => "(" ++ ", ".intercalate (m.args.map (·.ty.show)) ++ ")"
  | none, some g => g.takes
  | none, none =>
    match op with
    | .default => "(T?, T)"
    | .get => "(List T, Int) or (Json, Text)"
    | .zip => "(List A, List B)"
    | .size => "(Text), (Bytes), (Map K V) or (Set T)"
    | .lookup | .hasKey => "(Map K V, K)"
    | .put => "(Map K V, K, V)"
    | .remove => "(Map K V, K) or (Set T, T)"
    | .keys | .values | .entries => "(Map K V)"
    | .toMap => "(List { key: K, value: V }), K being a type a key can have"
    | .has | .add => "(Set T, T)"
    | .union | .intersect => "(Set T, Set T)"
    | .toList => "(Set T)"
    | .toSet => "(List T), T being a type whose values have an order"
    | .slice => "(Text, Int, Int) or (Bytes, Int, Int)"
    | .toText => "(Int), (Bool), (a sized integer), (Decimal), (Uuid), (Uri) or (Json)"
    | .contains | .indexOf => "(Text, Text) or (List T, T)"
    | .flatten => "(List List T)"
    | .sort => "(List T), T being a type whose values have an order"
    | .toInt => "(a sized integer)"
    | _ => ""

/-- Whether `to_text` takes the type. A date, a time, an instant and a duration have operations of their own, because
their values are numbers and `to_text` of a number is its digits. -/
def Scalar.texted (s : Scalar) : Bool := s.sized || s == .decimal || s == .uuid || s == .uri

/-- What an operator takes on its right and gives, when its left operand is of the scalar type. -/
def BinOp.scalar? : BinOp → Scalar → Option (Ty × Ty)
  | .add, .decimal | .sub, .decimal | .mul, .decimal => some (.scalar .decimal, .scalar .decimal)
  | .add, .duration | .sub, .duration => some (.scalar .duration, .scalar .duration)
  | .mul, .duration => some (.int, .scalar .duration)
  | .sub, .instant => some (.scalar .instant, .scalar .duration)
  | .lt, s | .le, s => if s.ordered then some (.scalar s, .bool) else none
  | _, _ => none

/-- The key and value types, if the type is an entry's. -/
def Ty.entryOf? : Ty → Option (Ty × Ty)
  | .record (.cons n k (.cons m v .nil)) => if n = "key" ∧ m = "value" then some (k, v) else none
  | _ => none

def Op.wrong (op : Op) (found : List Ty) : String :=
  s!"{op.name} takes {op.takes}, found ({", ".intercalate (found.map Ty.show)})"

/-- The result type for these argument types, or what the operation takes. -/
def Op.sig (op : Op) (args : List Ty) : Except String Ty :=
  match op.mono? with
  | some m => if args = m.args.map Base.ty then .ok m.res.ty else .error (op.wrong args)
  | none =>
    match op.gen? with
    | some g =>
      match g.sig args with
      | some t => .ok t
      | none => .error (op.wrong args)
    | none =>
      match op, args with
      | .default, [x, d] =>
        match x.optOf? with
        | some t => if d = t then .ok t else .error (op.wrong args)
        | none => .error (op.wrong args)
      | .size, [.text] | .size, [.scalar .bytes] | .size, [.map _ _] | .size, [.set _] => .ok .int
      | .lookup, [.map k v, x] => if x = k then .ok (Ty.opt v) else .error (op.wrong args)
      | .hasKey, [.map k _, x] => if x = k then .ok .bool else .error (op.wrong args)
      | .put, [.map k v, x, y] => if x = k ∧ y = v then .ok (.map k v) else .error (op.wrong args)
      | .remove, [.map k v, x] => if x = k then .ok (.map k v) else .error (op.wrong args)
      | .remove, [.set t, x] => if x = t then .ok (.set t) else .error (op.wrong args)
      | .keys, [.map k _] => .ok (.list k)
      | .values, [.map _ v] => .ok (.list v)
      | .entries, [.map k v] => .ok (.list (Ty.entry k v))
      | .toMap, [.list et] =>
        match et.entryOf? with
        | some (k, v) => if k.isKey then .ok (.map k v) else .error (op.wrong args)
        | none => .error (op.wrong args)
      | .has, [.set t, x] => if x = t then .ok .bool else .error (op.wrong args)
      | .add, [.set t, x] => if x = t then .ok (.set t) else .error (op.wrong args)
      | .union, [.set t, .set u] => if u = t then .ok (.set t) else .error (op.wrong args)
      | .intersect, [.set t, .set u] => if u = t then .ok (.set t) else .error (op.wrong args)
      | .toList, [.set t] => .ok (.list t)
      | .toSet, [.list t] => if t.isKey then .ok (.set t) else .error (op.wrong args)
      | .slice, [.text, .int, .int] => .ok .text
      | .slice, [.scalar .bytes, .int, .int] => .ok (.scalar .bytes)
      | .toText, [.int] | .toText, [.bool] | .toText, [.opaque] => .ok .text
      | .get, [.list t, .int] => .ok (Ty.opt t)
      | .get, [.opaque, .text] => .ok (Ty.opt .opaque)
      | .zip, [.list a, .list b] => .ok (.list (Ty.pair a b))
      | .toText, [.scalar s] => if s.texted then .ok .text else .error (op.wrong args)
      | .contains, [.text, .text] => .ok .bool
      | .contains, [.list t, x] => if x = t then .ok .bool else .error (op.wrong args)
      | .indexOf, [.text, .text] => .ok (Ty.opt .int)
      | .indexOf, [.list t, x] => if x = t then .ok (Ty.opt .int) else .error (op.wrong args)
      | .flatten, [.list (.list t)] => .ok (.list t)
      | .sort, [.list t] => if t.sortable then .ok (.list t) else .error (op.wrong args)
      | .toInt, [.scalar s] => if s.sized then .ok .int else .error (op.wrong args)
      | _, _ => .error (op.wrong args)

/-- What the next argument is expected to be, given the call's own expected type and the arguments before it. It
only helps the type checker with an argument that has no type of its own, such as `none` or `[]`. -/
def Op.expects (op : Op) (expect : Option Ty) (before : List Ty) : Option Ty :=
  match op.mono? with
  | some m => (m.args[before.length]?).map Base.ty
  | none =>
    match op.gen? with
    | some g => g.expects expect before
    | none =>
      match op, before with
      | .slice, [_] | .slice, [_, _] => some .int
      | .put, [] | .remove, [] | .add, [] | .union, [] | .intersect, [] => expect
      | .lookup, [.map k _] | .hasKey, [.map k _] | .put, [.map k _] | .remove, [.map k _] => some k
      | .put, [.map _ v, _] => some v
      | .remove, [.set t] | .has, [.set t] | .add, [.set t] => some t
      | .union, [.set t] | .intersect, [.set t] => some (.set t)
      | .toMap, [] =>
        match expect with
        | some (.map k v) => some (.list (Ty.entry k v))
        | _ => none
      | .toSet, [] =>
        match expect with
        | some (.set t) => some (.list t)
        | _ => none
      | .default, [] => expect.map Ty.opt
      | .default, [x] => x.optOf?
      | .contains, [.list t] | .indexOf, [.list t] => some t
      | .contains, [.text] | .indexOf, [.text] => some .text
      | .flatten, [] => expect.map .list
      | .sort, [] => expect
      -- A list is expected first, unless the result is JSON: then the first argument may be JSON itself.
      | .get, [] => (expect.bind Ty.optOf?).bind (fun t => if t = .opaque then none else some (.list t))
      | .get, [.list _] => some .int
      | .get, [.opaque] => some .text
      | .zip, [] =>
        match expect with
        | some (.list (.record (.cons "first" a (.cons "second" _ .nil)))) => some (.list a)
        | _ => none
      | .zip, [_] =>
        match expect with
        | some (.list (.record (.cons "first" _ (.cons "second" b .nil)))) => some (.list b)
        | _ => none
      | _, _ => none

def Op.run (op : Op) (args : List Value) : Option Value :=
  match op.mono? with
  | some m => applyFn m.args m.res m.f args
  | none =>
    match op.gen? with
    | some g => g.run args
    | none =>
      match op, args with
      | .default, [.tag n p, d] => if n = "none" then some d else some p
      | .size, [.text s] => some (.int (Text.size s))
      | .size, [.bytes bs] => some (.int bs.length)
      | .size, [.list vs] => some (.int vs.toList.length)
      | .lookup, [.list vs, x] => some (optValue ((vs.toList.find? (fun e => entryKey e == x)).map entryValue))
      | .hasKey, [.list vs, x] => some (.bool (vs.toList.any (fun e => entryKey e == x)))
      | .put, [.list vs, x, y] => some (Value.listOf (insertK (Value.entry x y) vs.toList))
      | .remove, [.list vs, x] => some (Value.listOf (vs.toList.filter (fun e => entryKey e != x)))
      | .keys, [.list vs] => some (Value.listOf (vs.toList.map entryKey))
      | .values, [.list vs] => some (Value.listOf (vs.toList.map entryValue))
      | .entries, [.list vs] => some (.list vs)
      | .toMap, [.list vs] => some (Value.listOf (insertAll vs.toList []))
      | .has, [.list vs, x] => some (.bool (vs.toList.contains x))
      | .add, [.list vs, x] => some (Value.listOf (insertK x vs.toList))
      | .union, [.list a, .list b] => some (Value.listOf (insertAll b.toList a.toList))
      | .intersect, [.list a, .list b] => some (Value.listOf (a.toList.filter (fun x => b.toList.contains x)))
      | .toList, [.list vs] => some (.list vs)
      | .toSet, [.list vs] => some (Value.listOf (insertAll vs.toList []))
      | .slice, [.text s, .int a, .int b] => some (.text (Text.slice s a b))
      | .slice, [.bytes bs, .int a, .int b] =>
        some (.bytes ((bs.take (Text.clamp b bs.length)).drop (Text.clamp a bs.length)))
      | .toText, [.int i] => some (.text (toString i))
      | .toText, [.bool b] => some (.text (if b then "true" else "false"))
      | .toText, [.decimal u s] => some (.text (Decimal.toText (u, s)))
      | .toText, [.text t] => some (.text t)
      | .contains, [.text a, .text b] => some (.bool (Text.contains a b))
      | .contains, [.list vs, x] => some (.bool (vs.toList.contains x))
      | .indexOf, [.text a, .text b] => some (Base.put (.opt .int) (Text.indexOf a b))
      | .indexOf, [.list vs, x] => some (Base.put (.opt .int) (indexIn x 0 vs.toList))
      | .flatten, [.list vss] => (flattenVals vss).map Value.listOf
      | .sort, [.list vs] => some (Value.listOf (sortL sortLe vs.toList))
      | .get, [.list vs, .int i] => some (optValue (if i < 0 then none else vs.toList[i.toNat]?))
      | .get, [.opaque j, .text n] => some (optValue ((JsonText.get j n).map Value.opaque))
      | .zip, [.list a, .list b] => some (Value.listOf (List.zipWith Value.pair a.toList b.toList))
      | .toText, [.opaque j] => some (.text j)
      | .toInt, [.int i] => some (.int i)
      | _, _ => none

end Flow
