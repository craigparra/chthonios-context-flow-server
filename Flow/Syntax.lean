/-!
The data of the flow language: types and values.

Lists of fields are written as data types of their own, beside `Ty` and `Value`, so that Lean can derive equality and
accept plain structural recursion. A union's case always carries a type. A case with nothing to carry has the empty
record, `Ty.unit`.
-/
namespace Flow

mutual
/-- A type of the flow language. Names are replaced by their definitions when the text is parsed. -/
inductive Ty where
  | bool | int | text | opaque
  | list (t : Ty)
  | record (fields : Fields)
  | union (cases : Fields)
  deriving DecidableEq, Repr
/-- Named types in order: a record's fields, or a union's cases. -/
inductive Fields where
  | nil
  | cons (name : String) (t : Ty) (rest : Fields)
  deriving DecidableEq, Repr
end

mutual
/-- A value of the flow language. -/
inductive Value where
  | bool (b : Bool) | int (i : Int) | text (s : String)
  /-- JSON the flow passes along and compares, as compact text with its keys sorted. -/
  | opaque (json : String)
  | list (vs : Values)
  | record (fields : VFields)
  | tag (name : String) (payload : Value)
  deriving DecidableEq, Repr
inductive Values where
  | nil
  | cons (v : Value) (rest : Values)
  deriving DecidableEq, Repr
inductive VFields where
  | nil
  | cons (name : String) (v : Value) (rest : VFields)
  deriving DecidableEq, Repr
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

end Flow
