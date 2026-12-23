import Flow.Syntax
import Flow.Ops
import Flow.Scalar
/-!
The type checker, and what it means for a value to have a type.

`typeOf` takes the type the surroundings expect, when they expect one, because a case such as `Wait` and the empty
list have no type of their own. When a type is expected, the type it returns is that type.
-/
namespace Flow

abbrev Ctx := List (String × Ty)
abbrev Env := List (String × Value)

mutual
/-- A value has a type. A record has its type's fields, by name and in order. -/
inductive HasType : Value → Ty → Prop where
  | bool : HasType (.bool b) .bool
  | int : HasType (.int i) .int
  | text : HasType (.text s) .text
  | opaque : HasType (.opaque j) .opaque
  | scalar : s.holds v = true → HasType v (.scalar s)
  | map : AllHave vs (Ty.entry k v) → ascending vs.toList = true → HasType (.list vs) (.map k v)
  | set : AllHave vs t → ascending vs.toList = true → HasType (.list vs) (.set t)
  | list : AllHave vs t → HasType (.list vs) (.list t)
  | record : FieldsHave fs ts → HasType (.record fs) (.record ts)
  | tag : cs.find? n = some ct → HasType p ct → HasType (.tag n p) (.union cs)
inductive AllHave : Values → Ty → Prop where
  | nil : AllHave .nil t
  | cons : HasType v t → AllHave vs t → AllHave (.cons v vs) t
inductive FieldsHave : VFields → Fields → Prop where
  | nil : FieldsHave .nil .nil
  | cons : HasType v t → FieldsHave vs ts → FieldsHave (.cons n v vs) (.cons n t ts)
end

mutual
/-- Decides `HasType`. -/
def hasType : Value → Ty → Bool
  | .bool _, .bool => true
  | .int _, .int => true
  | .text _, .text => true
  | .opaque _, .opaque => true
  | v, .scalar s => s.holds v
  | .list vs, .map k v => allHave vs (Ty.entry k v) && ascending vs.toList
  | .list vs, .set t => allHave vs t && ascending vs.toList
  | .list vs, .list t => allHave vs t
  | .record fs, .record ts => fieldsHave fs ts
  | .tag n p, .union cs =>
    match cs.find? n with
    | some ct => hasType p ct
    | none => false
  | _, _ => false
def allHave : Values → Ty → Bool
  | .nil, _ => true
  | .cons v vs, t => hasType v t && allHave vs t
def fieldsHave : VFields → Fields → Bool
  | .nil, .nil => true
  | .cons n v vs, .cons m t ts => n = m && hasType v t && fieldsHave vs ts
  | _, _ => false
end

/-- Returns `t` when nothing else is expected, or when `t` is what is expected. -/
def agree (expect : Option Ty) (t : Ty) : Except String Ty :=
  match expect with
  | none => pure t
  | some want => if want = t then pure t else throw s!"expected {want.show}, found {t.show}"

/-- Whether the expression is arithmetic or a comparison: an operator whose type doesn't depend on what is expected
of it. -/
def Expr.isArith : Expr → Bool
  | .bin .add _ _ | .bin .sub _ _ | .bin .mul _ _ | .bin .lt _ _ | .bin .le _ _ => true
  | _ => false

/-- The left operand of an operator on `Int`, as an `Int`. `first` is its type when nothing is expected of it, which
the type checker has already found, and the operand isn't typed again when that is `Int`. Nor is an operator typed
again: what is expected of it only decides whether its own type will do, which `agree` says. Anything else is typed
with `Int` expected, by `again`, as it always was: `default(none, 3) + 1` needs that. So a long sum is typed once. -/
def leftInt (first : Except String Ty) (arith : Bool) (again : Unit → Except String Ty) : Except String Ty :=
  match first with
  | .ok .int => .ok .int
  | _ => if arith then first.bind (agree (some .int)) else again ()

def Arms.tags : Arms → List String
  | .nil => []
  | .cons t _ _ rest => t :: rest.tags

/-- The first name that appears twice. -/
def firstDup : List String → Option String
  | [] => none
  | n :: rest => if rest.contains n then some n else firstDup rest

mutual
/-- The type of `e` under `ctx`. With `expect = some t`, the result is `t` or an error. -/
def typeOf (ctx : Ctx) (expect : Option Ty) (e : Expr) : Except String Ty :=
  match e with
  | .lit (.bool _) => agree expect .bool
  | .lit (.int i) =>
    -- A whole number is a sized integer where one is expected, when it fits.
    match expect with
    | some (.scalar s) =>
      if s.sized && s.holds (.int i) then pure (.scalar s)
      else if s.sized then throw s!"{i} isn't {(Ty.scalar s).show}"
      else agree expect .int
    | _ => agree expect .int
  | .lit (.text _) => agree expect .text
  | .lit _ => throw "only true, false, whole numbers and text can be written as literals"
  | .scalar s v => if s.holds v then agree expect (.scalar s) else throw s!"the literal isn't {s.name}"
  | .var x =>
    match ctx.lookup x with
    | some t => agree expect t
    | none => throw s!"the name {x} isn't bound here"
  | .field e f => do
    match ← typeOf ctx none e with
    | .record fs =>
      match fs.find? f with
      | some t => agree expect t
      | none => throw s!"{(Ty.record fs).show} has no field {f}"
    | t => throw s!".{f} needs a record, found {t.show}"
  | .record efs => do
    let hint := match expect with
      | some (.record fs) => fs
      | _ => .nil
    let fs ← typeFields ctx hint efs
    agree expect (.record fs)
  | .tag n p =>
    match expect with
    | some (.union cs) =>
      match cs.find? n with
      | some ct => do
        let _ ← typeOf ctx (some ct) p
        pure (.union cs)
      | none => throw s!"{(Ty.union cs).show} has no case {n}"
    | some t => throw s!"expected {t.show}, found the case {n}"
    | none => throw s!"can't tell which union the case {n} belongs to here"
  | .ite c t e => do
    let _ ← typeOf ctx (some .bool) c
    let tt ← typeOf ctx expect t
    let _ ← typeOf ctx (some tt) e
    pure tt
  | .matchOn e arms => do
    match ← typeOf ctx none e with
    | .union cs =>
      match firstDup arms.tags with
      | some d => throw s!"the case {d} appears twice in this match"
      | none =>
        if cs.names.all (fun n => arms.tags.contains n) then
          match ← typeArms ctx cs expect arms with
          | some t => pure t
          | none =>
            match expect with
            | some t => pure t
            | none => throw "can't tell the type of a match with no arms here"
        else throw s!"this match has no arm for {cs.names.filter (fun n => !arms.tags.contains n)}"
    | t => throw s!"match needs a union, found {t.show}"
  | .letIn x e body => do
    let t ← typeOf ctx none e
    typeOf ((x, t) :: ctx) expect body
  | .bin op l r =>
    -- An operator whose left operand is a scalar is typed by `BinOp.scalar?`. Any other is typed as it always was.
    let first := match op with
      | .add | .sub | .mul | .lt | .le => typeOf ctx none l
      | _ => .error ""
    match first with
    | .ok (.scalar s) =>
      match op.scalar? s with
      | some (rt, t) => do
        let _ ← typeOf ctx (some rt) r
        agree expect t
      | none => throw (s!"{op.show} isn't for {s.name}" ++ (if s.sized then ": use to_int(x)" else ""))
    | _ =>
    match op with
    | .add | .sub | .mul => do
      let _ ← leftInt first l.isArith (fun _ => typeOf ctx (some .int) l)
      let _ ← typeOf ctx (some .int) r
      agree expect .int
    | .lt | .le => do
      let _ ← leftInt first l.isArith (fun _ => typeOf ctx (some .int) l)
      let _ ← typeOf ctx (some .int) r
      agree expect .bool
    | .and | .or => do
      let _ ← typeOf ctx (some .bool) l
      let _ ← typeOf ctx (some .bool) r
      agree expect .bool
    | .eq | .ne => do
      let tl ← typeOf ctx none l
      let _ ← typeOf ctx (some tl) r
      agree expect .bool
    | .concat => do
      match ← typeOf ctx expect l with
      | .text => do
        let _ ← typeOf ctx (some .text) r
        pure .text
      | .list et => do
        let _ ← typeOf ctx (some (.list et)) r
        pure (.list et)
      | .scalar .bytes => do
        let _ ← typeOf ctx (some (.scalar .bytes)) r
        pure (.scalar .bytes)
      | t => throw s!"++ joins two texts or two lists, found {t.show}"
  | .not e => do
    let _ ← typeOf ctx (some .bool) e
    agree expect .bool
  | .listOp op xs x body => do
    match ← typeOf ctx none xs with
    | .list et =>
      match op with
      | .map => do
        let hint := match expect with
          | some (.list rt) => some rt
          | _ => none
        let bt ← typeOf ((x, et) :: ctx) hint body
        agree expect (.list bt)
      | .filter => do
        let _ ← typeOf ((x, et) :: ctx) (some .bool) body
        agree expect (.list et)
      | .all | .any => do
        let _ ← typeOf ((x, et) :: ctx) (some .bool) body
        agree expect .bool
      | .sortBy => do
        let kt ← typeOf ((x, et) :: ctx) none body
        if kt.sortable then agree expect (.list et)
        else throw s!"sort_by needs a key whose values have an order, which Int, Text and every scalar type but Bytes are, found {kt.show}"
    | t => throw s!"expected a list, found {t.show}"
  | .length xs => do
    match ← typeOf ctx none xs with
    | .list _ => agree expect .int
    | t => throw s!"length needs a list, found {t.show}"
  | .fold xs init acc x body => do
    match ← typeOf ctx none xs with
    | .list et => do
      let ti ← typeOf ctx expect init
      let _ ← typeOf ((x, et) :: (acc, ti) :: ctx) (some ti) body
      pure ti
    | t => throw s!"fold needs a list, found {t.show}"
  | .listLit es =>
    match expect with
    | some (.list et) => do
      typeElems ctx et es
      pure (.list et)
    | some t => throw s!"expected {t.show}, found a list"
    | none =>
      match es with
      | .nil => throw "can't tell the type of an empty list here"
      | .cons e rest => do
        let et ← typeOf ctx none e
        typeElems ctx et rest
        pure (.list et)
  | .call op args => do
    let ts ← (typeArgs ctx op expect [] args).mapError (fun e => s!"in {op.name}{op.takes}: {e}")
    let t ← op.sig ts
    agree expect t
  | .provided name params res args => do
    let shown := s!"{name}({params.showFields})"
    if args.size ≠ params.size then
      throw s!"{shown} takes {params.size} argument{if params.size = 1 then "" else "s"}, found {args.size}"
    (typeParams ctx params args).mapError (fun e => s!"in {shown}: {e}")
    if res.inhabited then agree expect res
    else throw s!"{shown}: no value has its result type, {res.show}"
/-- Checks a provided call's arguments, each against its parameter's type. -/
def typeParams (ctx : Ctx) (params : Fields) (es : Exprs) : Except String Unit :=
  match es, params with
  | .nil, .nil => pure ()
  | .cons e rest, .cons _ t ps => do
    let _ ← typeOf ctx (some t) e
    typeParams ctx ps rest
  | _, _ => throw "the wrong number of arguments"
/-- The types of a call's arguments. Each is checked against what the operation expects next, given those before. -/
def typeArgs (ctx : Ctx) (op : Op) (expect : Option Ty) (before : List Ty) (es : Exprs) : Except String (List Ty) :=
  match es with
  | .nil => pure []
  | .cons e rest => do
    let t ← typeOf ctx (op.expects expect before) e
    let ts ← typeArgs ctx op expect (before ++ [t]) rest
    pure (t :: ts)
/-- The types of a record's fields, in the order written. `hint` is what each field is expected to be. -/
def typeFields (ctx : Ctx) (hint : Fields) (efs : EFields) : Except String Fields :=
  match efs with
  | .nil => pure .nil
  | .cons n e rest => do
    let t ← typeOf ctx (hint.find? n) e
    let ts ← typeFields ctx hint rest
    pure (.cons n t ts)
/-- Checks that every element has the type `et`. -/
def typeElems (ctx : Ctx) (et : Ty) (es : Exprs) : Except String Unit :=
  match es with
  | .nil => pure ()
  | .cons e rest => do
    let _ ← typeOf ctx (some et) e
    typeElems ctx et rest
/-- The one type every arm has, or `none` when there are no arms. Each arm's case must be in `cs`. -/
def typeArms (ctx : Ctx) (cs : Fields) (expect : Option Ty) (arms : Arms) : Except String (Option Ty) :=
  match arms with
  | .nil => pure none
  | .cons tag x body rest =>
    match cs.find? tag with
    | none => throw s!"{(Ty.union cs).show} has no case {tag}"
    | some ct => do
      let t ← typeOf ((x, ct) :: ctx) expect body
      let _ ← typeArms ctx cs (some t) rest
      pure (some t)
end

end Flow
