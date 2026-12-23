import Flow.Syntax
import Flow.Text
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
  | int | text | bool | texts | ints | intOpt
  deriving DecidableEq, Repr

def Base.ty : Base → Ty
  | .int => .int | .text => .text | .bool => .bool
  | .texts => .list .text | .ints => .list .int | .intOpt => Ty.opt .int

/-- What a value of the type is in Lean. -/
@[reducible] def Base.T : Base → Type
  | .int => Int | .text => String | .bool => Bool
  | .texts => List String | .ints => List Int | .intOpt => Option Int

def textsOf : Values → Option (List String)
  | .nil => some []
  | .cons (.text s) rest => (textsOf rest).map (s :: ·)
  | .cons _ _ => none

def intsOf : Values → Option (List Int)
  | .nil => some []
  | .cons (.int i) rest => (intsOf rest).map (i :: ·)
  | .cons _ _ => none

def Base.put : (b : Base) → b.T → Value
  | .int, i => .int i
  | .text, s => .text s
  | .bool, x => .bool x
  | .texts, l => Value.listOf (l.map .text)
  | .ints, l => Value.listOf (l.map .int)
  | .intOpt, none => Value.none
  | .intOpt, some i => Value.some (.int i)

def Base.get : (b : Base) → Value → Option b.T
  | .int, .int i => some i
  | .text, .text s => some s
  | .bool, .bool x => some x
  | .texts, .list vs => textsOf vs
  | .ints, .list vs => intsOf vs
  | .intOpt, .tag n p => if n = "none" then some none else match p with
    | .int i => some (some i)
    | _ => none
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

def Op.all : List Op := [.default, .size, .split, .join, .trim, .contains, .startsWith, .endsWith, .replace, .slice, .indexOf, .chars, .upper, .lower, .toText, .parseInt, .get, .first, .last, .take, .drop, .reverse, .sort, .range, .sum, .flatten, .distinct]

def Op.ofName? (name : String) : Option Op := Op.all.find? (fun op => op.name == name)

/-- The operation as a function of plain types, when it is one. -/
def Op.mono? : Op → Option Mono
  | .size => some ⟨[.text], .int, Text.size⟩
  | .split => some ⟨[.text, .text], .texts, Text.split⟩
  | .join => some ⟨[.texts, .text], .text, Text.join⟩
  | .trim => some ⟨[.text], .text, Text.trim⟩
  | .startsWith => some ⟨[.text, .text], .bool, Text.startsWith⟩
  | .endsWith => some ⟨[.text, .text], .bool, Text.endsWith⟩
  | .replace => some ⟨[.text, .text, .text], .text, Text.replace⟩
  | .slice => some ⟨[.text, .int, .int], .text, Text.slice⟩
  | .chars => some ⟨[.text], .texts, Text.chars⟩
  | .upper => some ⟨[.text], .text, Text.upper⟩
  | .lower => some ⟨[.text], .text, Text.lower⟩
  | .parseInt => some ⟨[.text], .intOpt, Text.parseInt⟩
  | .range => some ⟨[.int, .int], .ints, fun a b => (List.range (b - a).toNat).map (fun (k : Nat) => a + (k : Int))⟩
  | .sum => some ⟨[.ints], .int, fun l => l.foldl (· + ·) 0⟩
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
  | .get => some (.pickN (fun l i => if i < 0 then none else l[i.toNat]?))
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

/-- The values in the order of their keys, `keys` and `vs` being as long as each other. Stuck unless every key is an
`Int` or every key is `Text`. -/
def sortByKeys (keys : Values) (vs : List Value) : Option (List Value) :=
  match intsOf keys with
  | some ks => some ((sortL (fun a b => intLe a.1 b.1) (ks.zip vs)).map (·.2))
  | none => (textsOf keys).map (fun ks => (sortL (fun a b => textLe a.1 b.1) (ks.zip vs)).map (·.2))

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
    | .toText => "(Int) or (Bool)"
    | .contains | .indexOf => "(Text, Text) or (List T, T)"
    | .flatten => "(List List T)"
    | .sort => "(List Int) or (List Text)"
    | _ => ""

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
      | .toText, [.int] | .toText, [.bool] => .ok .text
      | .contains, [.text, .text] => .ok .bool
      | .contains, [.list t, x] => if x = t then .ok .bool else .error (op.wrong args)
      | .indexOf, [.text, .text] => .ok (Ty.opt .int)
      | .indexOf, [.list t, x] => if x = t then .ok (Ty.opt .int) else .error (op.wrong args)
      | .flatten, [.list (.list t)] => .ok (.list t)
      | .sort, [.list .int] => .ok (.list .int)
      | .sort, [.list .text] => .ok (.list .text)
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
      | .default, [] => expect.map Ty.opt
      | .default, [x] => x.optOf?
      | .contains, [.list t] | .indexOf, [.list t] => some t
      | .contains, [.text] | .indexOf, [.text] => some .text
      | .flatten, [] => expect.map .list
      | .sort, [] => expect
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
      | .toText, [.int i] => some (.text (toString i))
      | .toText, [.bool b] => some (.text (if b then "true" else "false"))
      | .contains, [.text a, .text b] => some (.bool (Text.contains a b))
      | .contains, [.list vs, x] => some (.bool (vs.toList.contains x))
      | .indexOf, [.text a, .text b] => some (Base.put .intOpt (Text.indexOf a b))
      | .indexOf, [.list vs, x] => some (Base.put .intOpt (indexIn x 0 vs.toList))
      | .flatten, [.list vss] => (flattenVals vss).map Value.listOf
      | .sort, [.list vs] =>
        match intsOf vs with
        | some l => some (Base.put .ints (sortL intLe l))
        | none => (textsOf vs).map (fun l => Base.put .texts (sortL textLe l))
      | _, _ => none

end Flow
