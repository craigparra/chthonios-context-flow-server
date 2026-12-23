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

def Op.all : List Op := [.default, .size, .split, .join, .trim, .contains, .startsWith, .endsWith, .replace, .slice, .indexOf, .chars, .upper, .lower, .toText, .parseInt]

def Op.ofName? (name : String) : Option Op := Op.all.find? (fun op => op.name == name)

/-- The operation as a function of plain types, when it is one. -/
def Op.mono? : Op → Option Mono
  | .size => some ⟨[.text], .int, Text.size⟩
  | .split => some ⟨[.text, .text], .texts, Text.split⟩
  | .join => some ⟨[.texts, .text], .text, Text.join⟩
  | .trim => some ⟨[.text], .text, Text.trim⟩
  | .contains => some ⟨[.text, .text], .bool, Text.contains⟩
  | .startsWith => some ⟨[.text, .text], .bool, Text.startsWith⟩
  | .endsWith => some ⟨[.text, .text], .bool, Text.endsWith⟩
  | .replace => some ⟨[.text, .text, .text], .text, Text.replace⟩
  | .slice => some ⟨[.text, .int, .int], .text, Text.slice⟩
  | .indexOf => some ⟨[.text, .text], .intOpt, Text.indexOf⟩
  | .chars => some ⟨[.text], .texts, Text.chars⟩
  | .upper => some ⟨[.text], .text, Text.upper⟩
  | .lower => some ⟨[.text], .text, Text.lower⟩
  | .parseInt => some ⟨[.text], .intOpt, Text.parseInt⟩
  | .default | .toText => none

/-- What the operation takes, for a fault's message. -/
def Op.takes (op : Op) : String :=
  match op.mono? with
  | some m => "(" ++ ", ".intercalate (m.args.map (·.ty.show)) ++ ")"
  | none =>
    match op with
    | .default => "(T?, T)"
    | .toText => "(Int) or (Bool)"
    | _ => ""

def Op.wrong (op : Op) (found : List Ty) : String :=
  s!"{op.name} takes {op.takes}, found ({", ".intercalate (found.map Ty.show)})"

/-- The result type for these argument types, or what the operation takes. -/
def Op.sig (op : Op) (args : List Ty) : Except String Ty :=
  match op.mono? with
  | some m => if args = m.args.map Base.ty then .ok m.res.ty else .error (op.wrong args)
  | none =>
    match op, args with
    | .default, [x, d] =>
      match x.optOf? with
      | some t => if d = t then .ok t else .error (op.wrong args)
      | none => .error (op.wrong args)
    | .toText, [.int] | .toText, [.bool] => .ok .text
    | _, _ => .error (op.wrong args)

/-- What the next argument is expected to be, given the call's own expected type and the arguments before it. It
only helps the type checker with an argument that has no type of its own, such as `none` or `[]`. -/
def Op.expects (op : Op) (expect : Option Ty) (before : List Ty) : Option Ty :=
  match op.mono? with
  | some m => (m.args[before.length]?).map Base.ty
  | none =>
    match op, before with
    | .default, [] => expect.map Ty.opt
    | .default, [x] => x.optOf?
    | _, _ => none

def Op.run (op : Op) (args : List Value) : Option Value :=
  match op.mono? with
  | some m => applyFn m.args m.res m.f args
  | none =>
    match op, args with
    | .default, [.tag n p, d] => if n = "none" then some d else some p
    | .toText, [.int i] => some (.text (toString i))
    | .toText, [.bool b] => some (.text (if b then "true" else "false"))
    | _, _ => none

end Flow
