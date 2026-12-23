import Flow.Syntax
import Flow.World
import Flow.Typing
/-!
The evaluator. It is total: every expression gives a value, or `none` when it is stuck, and a well-typed
expression is never stuck (`Flow.eval_sound`).
-/
namespace Flow

def Values.append : Values → Values → Values
  | .nil, ys => ys
  | .cons v rest, ys => .cons v (rest.append ys)

def Values.length : Values → Nat
  | .nil => 0
  | .cons _ rest => rest.length + 1

/-- Applies `f` to each element. Stuck if `f` is stuck on any. -/
def mapVals (f : Value → Option Value) : Values → Option Values
  | .nil => some .nil
  | .cons v rest =>
    match f v, mapVals f rest with
    | some w, some ws => some (.cons w ws)
    | _, _ => none

/-- Keeps the elements for which `f` gives `true`. Stuck if `f` gives anything but a Bool. -/
def filterVals (f : Value → Option Value) : Values → Option Values
  | .nil => some .nil
  | .cons v rest =>
    match f v, filterVals f rest with
    | some (.bool true), some ws => some (.cons v ws)
    | some (.bool false), some ws => some ws
    | _, _ => none

/-- Whether `f` gives `true` for every element. Every element is evaluated. -/
def allVals (f : Value → Option Value) : Values → Option Bool
  | .nil => some true
  | .cons v rest =>
    match f v, allVals f rest with
    | some (.bool b), some bs => some (b && bs)
    | _, _ => none

def anyVals (f : Value → Option Value) : Values → Option Bool
  | .nil => some false
  | .cons v rest =>
    match f v, anyVals f rest with
    | some (.bool b), some bs => some (b || bs)
    | _, _ => none

/-- Folds from the left: `f` takes the value so far and the element. -/
def foldVals (f : Value → Value → Option Value) (init : Value) : Values → Option Value
  | .nil => some init
  | .cons v rest =>
    match f init v with
    | some next => foldVals f next rest
    | none => none

def evalBin (op : BinOp) (a b : Value) : Option Value :=
  match op, a, b with
  | .eq, a, b => some (.bool (decide (a = b)))
  | .ne, a, b => some (.bool (decide (a ≠ b)))
  | .add, .int x, .int y => some (.int (x + y))
  | .sub, .int x, .int y => some (.int (x - y))
  | .mul, .int x, .int y => some (.int (x * y))
  | .lt, .int x, .int y => some (.bool (decide (x < y)))
  | .le, .int x, .int y => some (.bool (decide (x ≤ y)))
  | .add, .decimal x s, .decimal y t => let r := Decimal.add (x, s) (y, t); some (.decimal r.1 r.2)
  | .sub, .decimal x s, .decimal y t => let r := Decimal.sub (x, s) (y, t); some (.decimal r.1 r.2)
  | .mul, .decimal x s, .decimal y t => let r := Decimal.mul (x, s) (y, t); some (.decimal r.1 r.2)
  | .lt, .decimal x s, .decimal y t => some (.bool (Decimal.lt (x, s) (y, t)))
  | .le, .decimal x s, .decimal y t => some (.bool (Decimal.le (x, s) (y, t)))
  | .lt, .float d x, .float _ y => some (.bool (decide (floatKey d x < floatKey d y)))
  | .le, .float d x, .float _ y => some (.bool (decide (floatKey d x ≤ floatKey d y)))
  | .and, .bool x, .bool y => some (.bool (x && y))
  | .or, .bool x, .bool y => some (.bool (x || y))
  | .concat, .text x, .text y => some (.text (x ++ y))
  | .concat, .list x, .list y => some (.list (x.append y))
  | .concat, .bytes x, .bytes y => some (.bytes (x ++ y))
  | _, _, _ => none

mutual
/-- The value of `e` under `env`, or `none` when it is stuck. -/
def eval (wd : World) (env : Env) (e : Expr) : Option Value :=
  match e with
  | .lit v => some v
  | .scalar _ v => some v
  | .var x => env.lookup x
  | .field e f =>
    match eval wd env e with
    | some (.record fs) => fs.find? f
    | _ => none
  | .record efs => (evalFields wd env efs).map .record
  | .tag n p => (eval wd env p).map (.tag n)
  | .ite c t e =>
    match eval wd env c with
    | some (.bool true) => eval wd env t
    | some (.bool false) => eval wd env e
    | _ => none
  | .matchOn e arms =>
    match eval wd env e with
    | some (.tag n p) => evalArms wd env n p arms
    | _ => none
  | .letIn x e body =>
    match eval wd env e with
    | some v => eval wd ((x, v) :: env) body
    | none => none
  | .bin op l r =>
    match eval wd env l, eval wd env r with
    | some a, some b => evalBin op a b
    | _, _ => none
  | .not e =>
    match eval wd env e with
    | some (.bool b) => some (.bool (!b))
    | _ => none
  | .listOp op xs x body =>
    match eval wd env xs with
    | some (.list vs) =>
      match op with
      | .map => (mapVals (fun v => eval wd ((x, v) :: env) body) vs).map .list
      | .filter => (filterVals (fun v => eval wd ((x, v) :: env) body) vs).map .list
      | .all => (allVals (fun v => eval wd ((x, v) :: env) body) vs).map .bool
      | .any => (anyVals (fun v => eval wd ((x, v) :: env) body) vs).map .bool
      | .sortBy =>
        match mapVals (fun v => eval wd ((x, v) :: env) body) vs with
        | some keys => some (Value.listOf (sortByKeys keys vs.toList))
        | none => none
    | _ => none
  | .length xs =>
    match eval wd env xs with
    | some (.list vs) => some (.int vs.length)
    | _ => none
  | .fold xs init acc x body =>
    match eval wd env xs, eval wd env init with
    | some (.list vs), some i => foldVals (fun a v => eval wd ((x, v) :: (acc, a) :: env) body) i vs
    | _, _ => none
  | .listLit es => (evalList wd env es).map .list
  | .call op args =>
    match evalList wd env args with
    | some vs => op.run vs.toList
    | none => none
  | .provided name params res args =>
    match evalList wd env args with
    | some vs => wd name params res vs.toList
    | none => none
def evalFields (wd : World) (env : Env) (efs : EFields) : Option VFields :=
  match efs with
  | .nil => some .nil
  | .cons n e rest =>
    match eval wd env e, evalFields wd env rest with
    | some v, some vs => some (.cons n v vs)
    | _, _ => none
def evalList (wd : World) (env : Env) (es : Exprs) : Option Values :=
  match es with
  | .nil => some .nil
  | .cons e rest =>
    match eval wd env e, evalList wd env rest with
    | some v, some vs => some (.cons v vs)
    | _, _ => none
/-- Takes the first arm for the case `n`, with the payload `p` bound to the arm's name. -/
def evalArms (wd : World) (env : Env) (n : String) (p : Value) (arms : Arms) : Option Value :=
  match arms with
  | .nil => none
  | .cons t x body rest => if t = n then eval wd ((x, p) :: env) body else evalArms wd env n p rest
end

/-- The first element, in order, for which `probe` finds something. -/
def firstOver {α : Type} (probe : Value → Option α) : Values → Option α
  | .nil => none
  | .cons v rest =>
    match probe v with
    | some found => some found
    | none => firstOver probe rest

/-- As `firstOver`, through a fold: `step` gives the value so far for the next element. -/
def firstInFold {α : Type} (probe : Value → Value → Option α) (step : Value → Value → Option Value) (init : Value) :
    Values → Option α
  | .nil => none
  | .cons v rest =>
    match probe init v with
    | some found => some found
    | none =>
      match step init v with
      | some next => firstInFold probe step next rest
      | none => none

mutual
/-- The first call of a provided interface, in the order `eval` meets them, that the world doesn't answer: its name,
its parameters and its arguments' values. `none` when every call that is reached is answered, and when the
expression is stuck before it reaches one. It is what a run that stops for want of an answer says it needs. Nothing
is proved about it: a checked flow in a world that fits is never stuck. -/
def firstUnanswered (wd : World) (env : Env) (e : Expr) : Option (String × Fields × List Value) :=
  match e with
  | .lit _ => none
  | .scalar _ _ => none
  | .var _ => none
  | .field e _ => firstUnanswered wd env e
  | .record efs => firstUnansweredFields wd env efs
  | .tag _ p => firstUnanswered wd env p
  | .ite c t e =>
    match firstUnanswered wd env c with
    | some found => some found
    | none =>
      match eval wd env c with
      | some (.bool true) => firstUnanswered wd env t
      | some (.bool false) => firstUnanswered wd env e
      | _ => none
  | .matchOn e arms =>
    match firstUnanswered wd env e with
    | some found => some found
    | none =>
      match eval wd env e with
      | some (.tag n p) => firstUnansweredArms wd env n p arms
      | _ => none
  | .letIn x e body =>
    match firstUnanswered wd env e with
    | some found => some found
    | none =>
      match eval wd env e with
      | some v => firstUnanswered wd ((x, v) :: env) body
      | none => none
  | .bin _ l r =>
    match firstUnanswered wd env l with
    | some found => some found
    | none => firstUnanswered wd env r
  | .not e => firstUnanswered wd env e
  | .listOp _ xs x body =>
    match firstUnanswered wd env xs with
    | some found => some found
    | none =>
      match eval wd env xs with
      | some (.list vs) => firstOver (fun v => firstUnanswered wd ((x, v) :: env) body) vs
      | _ => none
  | .length xs => firstUnanswered wd env xs
  | .fold xs init acc x body =>
    match firstUnanswered wd env xs with
    | some found => some found
    | none =>
      match firstUnanswered wd env init with
      | some found => some found
      | none =>
        match eval wd env xs, eval wd env init with
        | some (.list vs), some i =>
          firstInFold (fun a v => firstUnanswered wd ((x, v) :: (acc, a) :: env) body)
            (fun a v => eval wd ((x, v) :: (acc, a) :: env) body) i vs
        | _, _ => none
  | .listLit es => firstUnansweredList wd env es
  | .call _ args => firstUnansweredList wd env args
  | .provided name params res args =>
    match firstUnansweredList wd env args with
    | some found => some found
    | none =>
      match evalList wd env args with
      | some vs => if (wd name params res vs.toList).isNone then some (name, params, vs.toList) else none
      | none => none
def firstUnansweredFields (wd : World) (env : Env) (efs : EFields) : Option (String × Fields × List Value) :=
  match efs with
  | .nil => none
  | .cons _ e rest =>
    match firstUnanswered wd env e with
    | some found => some found
    | none => firstUnansweredFields wd env rest
def firstUnansweredList (wd : World) (env : Env) (es : Exprs) : Option (String × Fields × List Value) :=
  match es with
  | .nil => none
  | .cons e rest =>
    match firstUnanswered wd env e with
    | some found => some found
    | none => firstUnansweredList wd env rest
def firstUnansweredArms (wd : World) (env : Env) (n : String) (p : Value) (arms : Arms) :
    Option (String × Fields × List Value) :=
  match arms with
  | .nil => none
  | .cons t x body rest =>
    if t = n then firstUnanswered wd ((x, p) :: env) body else firstUnansweredArms wd env n p rest
end

end Flow
