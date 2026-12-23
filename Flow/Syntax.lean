import Lean.ToExpr
/-!
The data of the flow language: types and values.

Lists of fields are written as data types of their own, beside `Ty` and `Value`, so that Lean can derive equality and
accept plain structural recursion. A union's case always carries a type. A case with nothing to carry has the empty
record, `Ty.unit`.
-/
namespace Flow

/-- A type whose values have no parts: a sized integer, a decimal, a float, bytes, a date, a time, an instant, a
duration or an identifier. `Flow/Scalar.lean` says which values each holds. -/
inductive Scalar where
  | int8 | int16 | int32 | int64 | uint8 | uint16 | uint32 | uint64
  | decimal | float32 | float64 | bytes | date | time | instant | duration | uuid | uri
  deriving DecidableEq, Repr, Lean.ToExpr

def Scalar.all : List Scalar :=
  [.int8, .int16, .int32, .int64, .uint8, .uint16, .uint32, .uint64,
   .decimal, .float32, .float64, .bytes, .date, .time, .instant, .duration, .uuid, .uri]

/-- The type as it is written in the flow language. -/
def Scalar.name : Scalar → String
  | .int8 => "Int8" | .int16 => "Int16" | .int32 => "Int32" | .int64 => "Int64"
  | .uint8 => "UInt8" | .uint16 => "UInt16" | .uint32 => "UInt32" | .uint64 => "UInt64"
  | .decimal => "Decimal" | .float32 => "Float32" | .float64 => "Float64" | .bytes => "Bytes"
  | .date => "Date" | .time => "Time" | .instant => "Instant" | .duration => "Duration"
  | .uuid => "Uuid" | .uri => "Uri"

/-- The least and the greatest of a sized integer. -/
def Scalar.range? : Scalar → Option (Int × Int)
  | .int8 => some (-128, 127)
  | .int16 => some (-32768, 32767)
  | .int32 => some (-2147483648, 2147483647)
  | .int64 => some (-9223372036854775808, 9223372036854775807)
  | .uint8 => some (0, 255)
  | .uint16 => some (0, 65535)
  | .uint32 => some (0, 4294967295)
  | .uint64 => some (0, 18446744073709551615)
  | _ => none

def Scalar.ofName? (name : String) : Option Scalar := Scalar.all.find? (fun s => s.name == name)

/-- Whether the type is an integer of a fixed size. -/
def Scalar.sized (s : Scalar) : Bool := s.range?.isSome


mutual
/-- A type of the flow language. Names are replaced by their definitions when the text is parsed. -/
inductive Ty where
  | bool | int | text | opaque
  | scalar (s : Scalar)
  /-- A map: its entries, `{ key, value }`, in the order of their keys, each key once. -/
  | map (k v : Ty)
  /-- A set: its elements in order, each once. -/
  | set (t : Ty)
  | list (t : Ty)
  | record (fields : Fields)
  | union (cases : Fields)
  deriving DecidableEq, Repr, Lean.ToExpr
/-- Named types in order: a record's fields, or a union's cases. -/
inductive Fields where
  | nil
  | cons (name : String) (t : Ty) (rest : Fields)
  deriving DecidableEq, Repr, Lean.ToExpr
end

mutual
/-- A value of the flow language. -/
inductive Value where
  | bool (b : Bool) | int (i : Int) | text (s : String)
  /-- JSON the flow passes along and compares, as compact text with its keys sorted. -/
  | opaque (json : String)
  /-- An exact decimal: `unscaled` divided by ten to the `scale`. `12.50` is 1250 at scale 2. -/
  | decimal (unscaled : Int) (scale : Nat)
  /-- A float, as the bits of its IEEE 754 form: 64 of them when `double`, or 32. -/
  | float (double : Bool) (bits : Nat)
  | bytes (bs : List Nat)
  | list (vs : Values)
  | record (fields : VFields)
  | tag (name : String) (payload : Value)
  deriving DecidableEq, Repr, Lean.ToExpr
inductive Values where
  | nil
  | cons (v : Value) (rest : Values)
  deriving DecidableEq, Repr, Lean.ToExpr
inductive VFields where
  | nil
  | cons (name : String) (v : Value) (rest : VFields)
  deriving DecidableEq, Repr, Lean.ToExpr
end

def Fields.ofList : List (String × Ty) → Fields
  | [] => .nil
  | (n, t) :: rest => .cons n t (Fields.ofList rest)

def Fields.toList : Fields → List (String × Ty)
  | .nil => []
  | .cons n t rest => (n, t) :: rest.toList

def Fields.find? : Fields → String → Option Ty
  | .nil, _ => none
  | .cons n t rest, x => if n = x then some t else rest.find? x

def Fields.names : Fields → List String
  | .nil => []
  | .cons n _ rest => n :: rest.names

def Values.ofList : List Value → Values
  | [] => .nil
  | v :: rest => .cons v (Values.ofList rest)

def Values.toList : Values → List Value
  | .nil => []
  | .cons v rest => v :: rest.toList

def VFields.ofList : List (String × Value) → VFields
  | [] => .nil
  | (n, v) :: rest => .cons n v (VFields.ofList rest)

def VFields.toList : VFields → List (String × Value)
  | .nil => []
  | .cons n v rest => (n, v) :: rest.toList

def VFields.find? : VFields → String → Option Value
  | .nil, _ => none
  | .cons n v rest, x => if n = x then some v else rest.find? x

/-- The type with one value, which a case carries when it has nothing to say. -/
def Ty.unit : Ty := .record .nil
def Value.unit : Value := .record .nil

def Ty.recordOf (fields : List (String × Ty)) : Ty := .record (Fields.ofList fields)
def Ty.cases (cases : List (String × Ty)) : Ty := .union (Fields.ofList cases)
def Value.recordOf (fields : List (String × Value)) : Value := .record (VFields.ofList fields)
def Value.listOf (vs : List Value) : Value := .list (Values.ofList vs)
/-- A case that carries nothing. -/
def Value.tag0 (name : String) : Value := .tag name Value.unit

/-- `T?`: the union of `none` and `some T`. -/
def Ty.opt (t : Ty) : Ty := .union (.cons "none" Ty.unit (.cons "some" t .nil))
def Value.none : Value := Value.tag0 "none"
def Value.some (v : Value) : Value := .tag "some" v

/-- The payload type when `t` is an optional, `T?`. -/
def Ty.optOf? : Ty → Option Ty
  | .union (.cons "none" (.record .nil) (.cons "some" t .nil)) => some t
  | _ => none

inductive BinOp where
  | add | sub | mul | eq | ne | lt | le | and | or | concat
  deriving DecidableEq, Repr, Lean.ToExpr

/-- A built-in operation, called by name with its arguments. `Flow/Ops.lean` says what each takes and computes. -/
inductive Op where
  | default
  | size | split | join | trim | contains | startsWith | endsWith | replace | slice | indexOf | chars | upper | lower | toText | parseInt
  | get | first | last | take | drop | reverse | sort | range | sum | flatten | distinct
  | div | mod | abs | min | max | toInt
  | addDays | daysBetween | year | month | day | weekday | hour | minute | second | nanosecond | dateOf | timeOf | instant
  | addDuration | seconds | nanoseconds | toSeconds | toNanoseconds | parseDate | parseTime | parseInstant | parseDuration | dateToText | timeToText | instantToText | durationToText
  | parseUuid | parseUri
  | lookup | hasKey | put | remove | keys | values | entries | toMap
  | has | add | union | intersect | toList | toSet
  | jsonAt | asText | asInt | asBool | asList | toJson | zip
  | toHex | fromHex | toBase64 | fromBase64
  | round | divide | toDecimal | parseDecimal | scale
  | toInt8 | toInt16 | toInt32 | toInt64 | toUInt8 | toUInt16 | toUInt32 | toUInt64
  deriving DecidableEq, Repr, Lean.ToExpr

inductive ListOp where
  | map | filter | all | any | sortBy
  deriving DecidableEq, Repr, Lean.ToExpr

mutual
/-- An expression of the flow language. It has no recursion and no loop, so it always terminates. -/
inductive Expr where
  | lit (v : Value)
  /-- A literal of a scalar type, `Date "2026-12-23"`: the type and its value, read when the flow is loaded. -/
  | scalar (s : Scalar) (v : Value)
  | var (x : String)
  | field (e : Expr) (f : String)
  | record (fields : EFields)
  /-- A case of a union. A case that carries nothing has the empty record as its payload. -/
  | tag (name : String) (payload : Expr)
  | ite (c t e : Expr)
  | matchOn (e : Expr) (arms : Arms)
  | letIn (x : String) (e body : Expr)
  | bin (op : BinOp) (l r : Expr)
  | not (e : Expr)
  /-- `map(xs, x => body)` and its kin. -/
  | listOp (op : ListOp) (xs : Expr) (x : String) (body : Expr)
  | length (xs : Expr)
  /-- `fold(xs, init, acc, x => body)`. -/
  | fold (xs init : Expr) (acc x : String) (body : Expr)
  | listLit (es : Exprs)
  | call (op : Op) (args : Exprs)
  /-- A call of a provided interface: a function the flow uses and doesn't define. It carries the interface's name,
  its parameters and its result type, which its declaration gave. -/
  | provided (name : String) (params : Fields) (res : Ty) (args : Exprs)
  deriving DecidableEq, Repr, Lean.ToExpr
inductive EFields where
  | nil
  | cons (name : String) (e : Expr) (rest : EFields)
  deriving DecidableEq, Repr, Lean.ToExpr
inductive Exprs where
  | nil
  | cons (e : Expr) (rest : Exprs)
  deriving DecidableEq, Repr, Lean.ToExpr
/-- The arms of a `match`: a case, the name its payload is bound to, and the result. -/
inductive Arms where
  | nil
  | cons (tag : String) (x : String) (body : Expr) (rest : Arms)
  deriving DecidableEq, Repr, Lean.ToExpr
end

def Exprs.size : Exprs → Nat
  | .nil => 0
  | .cons _ rest => rest.size + 1

def Fields.size : Fields → Nat
  | .nil => 0
  | .cons _ _ rest => rest.size + 1

mutual
/-- Whether the type has a value. Every type has one but a union with no case that has. A provided interface may
not promise a result of a type with no value, because nothing could keep the promise. -/
def Ty.inhabited : Ty → Bool
  | .record fs => fs.allInhabited
  | .union cs => cs.anyInhabited []
  | _ => true
def Fields.allInhabited : Fields → Bool
  | .nil => true
  | .cons _ t rest => t.inhabited && rest.allInhabited
/-- Whether some case has a value. A case named as an earlier one is passed over, because a value of that name is
of the earlier case. -/
def Fields.anyInhabited (seen : List String) : Fields → Bool
  | .nil => false
  | .cons n t rest => (!seen.contains n && t.inhabited) || rest.anyInhabited (n :: seen)
end

/-- An entry of a map. -/
def Ty.entry (k v : Ty) : Ty := .record (.cons "key" k (.cons "value" v .nil))
def Value.entry (k v : Value) : Value := .record (.cons "key" k (.cons "value" v .nil))

/-- An element of `zip`'s result. -/
def Ty.pair (a b : Ty) : Ty := .record (.cons "first" a (.cons "second" b .nil))
def Value.pair (a b : Value) : Value := .record (.cons "first" a (.cons "second" b .nil))

/-- Whether `sort` and `sort_by` take the type: its values have an order. -/
def Ty.sortable : Ty → Bool
  | .int | .text => true
  | .scalar s => s != .bytes
  | _ => false

/-- Whether the type can be a map's key or a set's element: its values are whole numbers or text, so they have one
order. A `Decimal` isn't, because `1.0` and `1.00` are one number and two values. -/
def Ty.isKey : Ty → Bool
  | .int | .text => true
  | .scalar s => s.sized || s == .date || s == .time || s == .instant || s == .duration || s == .uuid || s == .uri
  | _ => false

/-- Whether a map with this key is a JSON object: the key's values are text. -/
def Ty.textKey : Ty → Bool
  | .text | .scalar .uuid | .scalar .uri => true
  | _ => false

/-- The union the language defines for `round` and `divide`. -/
def Ty.rounding : Ty :=
  .union (.cons "HalfEven" Ty.unit (.cons "HalfUp" Ty.unit (.cons "Down" Ty.unit (.cons "Up" Ty.unit
    (.cons "Floor" Ty.unit (.cons "Ceiling" Ty.unit .nil))))))

/-- The operator as it is written. -/
def BinOp.show : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<="
  | .and => "&&" | .or => "||" | .concat => "++"

mutual
/-- A type as it is written in the flow language. -/
def Ty.show : Ty → String
  | .bool => "Bool" | .int => "Int" | .text => "Text" | .opaque => "Json"
  | .scalar s => s.name
  | .map k v => "Map " ++ k.show ++ " " ++ v.show
  | .set t => "Set " ++ t.show
  | .list t => "List " ++ t.show
  | .record fs => "{" ++ Fields.showFields fs ++ "}"
  | .union (.cons "none" (.record .nil) (.cons "some" t .nil)) => "(" ++ t.show ++ ")?"
  | .union cs => "(" ++ Fields.showCases cs ++ ")"
def Fields.showFields : Fields → String
  | .nil => ""
  | .cons n t .nil => n ++ ": " ++ t.show
  | .cons n t rest => n ++ ": " ++ t.show ++ ", " ++ rest.showFields
def Fields.showCases : Fields → String
  | .nil => "|"
  | .cons n (.record .nil) .nil => "| " ++ n
  | .cons n t .nil => "| " ++ n ++ " " ++ t.show
  | .cons n (.record .nil) rest => "| " ++ n ++ " " ++ rest.showCases
  | .cons n t rest => "| " ++ n ++ " " ++ t.show ++ " " ++ rest.showCases
end

end Flow
