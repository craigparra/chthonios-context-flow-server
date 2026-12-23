import Lean.ToExpr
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
  deriving DecidableEq, Repr, Lean.ToExpr

inductive ListOp where
  | map | filter | all | any | sortBy
  deriving DecidableEq, Repr, Lean.ToExpr

mutual
/-- An expression of the flow language. It has no recursion and no loop, so it always terminates. -/
inductive Expr where
  | lit (v : Value)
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

mutual
/-- Whether the expression uses what `language 2` added, anywhere: a call of a built-in operation, or `sort_by`. -/
def Expr.hasCall : Expr → Bool
  | .lit _ | .var _ => false
  | .field e _ => e.hasCall
  | .record fs => fs.hasCall
  | .tag _ p => p.hasCall
  | .ite c t e => c.hasCall || t.hasCall || e.hasCall
  | .matchOn e arms => e.hasCall || arms.hasCall
  | .letIn _ e body => e.hasCall || body.hasCall
  | .bin _ l r => l.hasCall || r.hasCall
  | .not e => e.hasCall
  | .listOp op xs _ body => op == .sortBy || xs.hasCall || body.hasCall
  | .length xs => xs.hasCall
  | .fold xs init _ _ body => xs.hasCall || init.hasCall || body.hasCall
  | .listLit es => es.hasCall
  | .call _ _ => true
def EFields.hasCall : EFields → Bool
  | .nil => false
  | .cons _ e rest => e.hasCall || rest.hasCall
def Exprs.hasCall : Exprs → Bool
  | .nil => false
  | .cons e rest => e.hasCall || rest.hasCall
def Arms.hasCall : Arms → Bool
  | .nil => false
  | .cons _ _ body rest => body.hasCall || rest.hasCall
end

mutual
/-- A type as it is written in the flow language. -/
def Ty.show : Ty → String
  | .bool => "Bool" | .int => "Int" | .text => "Text" | .opaque => "Opaque"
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
