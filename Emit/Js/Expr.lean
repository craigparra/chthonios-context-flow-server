import Flow.Structure
import Emit.Graph
import Emit.Js.Types
import Emit.Js.Ops
import Emit.Js.Scalars
import Emit.Js.Library
/-!
An expression of the flow language as JavaScript.

The walk carries the type of each expression, as the type checker passes it down, because JavaScript needs a class
for every record and every case. Every expression becomes one JavaScript expression, in brackets wherever two could be
read two ways: a `match` is a function called where it stands, and a `let` is a block called where it stands, which
names its value on a line of its own. JavaScript evaluates what it is given
from left to right, as Lean does, and a part that Lean always evaluates is never one JavaScript may skip when the part
calls a provided interface.
-/
namespace Emit.Js
open Flow

structure Scope where
  /-- A name of the flow language, to its JavaScript. The innermost binding is first. -/
  names : List (String × String)
  /-- Every JavaScript name taken in this function. -/
  used : List String
  /-- What a record that has no name yet is named after. -/
  hint : String

abbrev C := StateT Scope M

/-- What a checked flow never holds. Nothing is refused: this says the generator itself is at fault. -/
def unsupported (what : String) : C α :=
  throw s!"flow emit has no JavaScript for {what}, which the checker never lets through: a fault in the generator"

/-- A JavaScript name nothing in the function has. -/
def freshName (wanted : String) : C String := do
  let sc ← get
  let pick := (([wanted] ++ (List.range 1000).map (fun i => s!"{wanted}_{i + 2}")).find? (fun c => !sc.used.contains c)).getD wanted
  set { sc with used := pick :: sc.used }
  pure pick

/-- Runs `k` with `x` bound to a fresh JavaScript name, which it is given. -/
def withVar (x : String) (k : String → C α) : C α := do
  let px ← freshName (lowerCamel x)
  let before := (← get).names
  modify (fun sc => { sc with names := (x, px) :: sc.names })
  let a ← k px
  modify (fun sc => { sc with names := before })
  pure a

def typed (ctx : Ctx) (e : Expr) : C Ty :=
  match typeOf ctx none e with
  | .ok t => pure t
  | .error err => throw s!"the generator can't type part of an expression: {err}"

def exprsList : Exprs → List Expr
  | .nil => []
  | .cons e rest => e :: exprsList rest

def armsList : Arms → List (String × String × Expr)
  | .nil => []
  | .cons tag x body rest => (tag, x, body) :: armsList rest

/-- The ways to round, each with what it carries, which is nothing. -/
def roundingCases : List (String × Ty) :=
  match Ty.rounding with
  | .union cs => cs.toList
  | _ => []

mutual
/-- `e`, whose type is `t`, as JavaScript. -/
partial def compile (ctx : Ctx) (t : Ty) (e : Expr) : C String := do
  match e with
  | .lit (.bool b) => pure (if b then "true" else "false")
  | .lit (.int i) => pure (intLit i)
  | .lit (.text s) => pure (jsString s)
  | .lit _ => unsupported "this literal"
  | .scalar s v => do
    (nameTy "" (.scalar s) : M Unit)
    match scalarLiteral s v with
    | some text => pure text
    | none => unsupported s!"a literal of {s.name}"
  | .var x =>
    match (← get).names.lookup x with
    | some px => pure px
    | none => throw s!"the name {x} isn't bound here"
  | .field r f => do
    let tr ← typed ctx r
    let c ← compile ctx tr r
    let name := match tr with
      | .record fs => jsField fs f
      | _ => lowerCamel f
    pure s!"{c}.{name}"
  | .record efs =>
    match t with
    | .record fs => do
      let cls ← (classOf (← get).hint fs : M String)
      let parts ← compileFields ctx fs efs
      let fields := parts.map (fun (n, c) => s!"{jsField fs n}: {c}")
      let short := "new T." ++ cls ++ "({ " ++ ", ".intercalate fields ++ " })"
      if parts.isEmpty then pure s!"new T.{cls}()"
      -- A record of many fields has each on a line of its own, in the order it was written.
      else if short.length <= 100 && !short.contains '\n' then pure short
      else pure ("new T." ++ cls ++ "({\n" ++ "\n".intercalate (indent (fields.map (· ++ ","))) ++ "\n})")
    | _ => throw s!"a record where {t.show} is expected"
  | .tag n p =>
    match t.optOf?, t with
    | some inner, _ =>
      if n == "none" then pure "null"
      else if nullable inner then do pure s!"new $.Some({← compile ctx inner p})"
      else compile ctx inner p
    | none, .union cs =>
      match cs.find? n with
      | some ct => do
        let cls ← (caseClass n ct : M String)
        if ct == Ty.unit then pure s!"new T.{cls}()"
        else do pure s!"new T.{cls}({← compile ctx ct p})"
      | none => throw s!"{t.show} has no case {n}"
    | none, _ => throw s!"the case {n} where {t.show} is expected"
  | .ite c a b => do
    let cc ← compile ctx .bool c
    let ca ← compile ctx t a
    let cb ← compile ctx t b
    pure s!"({cc} ? {ca} : {cb})"
  | .matchOn subject arms => do
    let ts ← typed ctx subject
    let cs ← compile ctx ts subject
    let held ← freshName "matched"
    -- One arm: its result, with its name bound to `payload` where the arm reads it.
    let arm := fun (x : String) (ct : Ty) (payload : String) (body : Expr) => do
      if x == "_" then compile ctx t body
      else withVar x (fun px => do
        let cb ← compile ((x, ct) :: ctx) t body
        if !(wordsIn cb).contains px then pure cb
        else if ct == Ty.unit then do pure s!"(({px}) => {cb})({← compile ctx Ty.unit (.record .nil)})"
        else pure s!"(({px}) => {cb})({payload})")
    match ts.optOf?, ts with
    | some inner, _ => do
      let noneArm ← match armsList arms |>.find? (·.1 == "none") with
        | some (_, x, body) => arm x Ty.unit "" body
        | none => throw "a match on an optional with no arm for none"
      let someArm ← match armsList arms |>.find? (·.1 == "some") with
        | some (_, x, body) => arm x inner (if nullable inner then s!"{held}.value" else held) body
        | none => throw "a match on an optional with no arm for some"
      pure s!"(({held}) => ({held} === null ? {noneArm} : {someArm}))({cs})"
    | none, .union cases => do
      let mut chain : String := "$.unreachable()"
      for (tag, x, body) in (armsList arms).reverse do
        match cases.find? tag with
        | none => throw s!"{ts.show} has no case {tag}"
        | some ct => do
          let cls ← (caseClass tag ct : M String)
          let cb ← arm x ct s!"{held}.value" body
          chain := s!"{held} instanceof T.{cls} ? {cb} : {chain}"
      pure s!"(({held}) => ({chain}))({cs})"
    | none, other => throw s!"a match on {other.show}"
  | .letIn x v body => do
    let tv ← typed ctx v
    let cv ← compile ctx tv v
    withVar x (fun px => do
      let cb ← compile ((x, tv) :: ctx) t body
      -- A block, so that the value is named on a line of its own before the code that uses it. The name is one
      -- nothing else in the function has, so the value never reads it.
      pure ("(() => {\n" ++ "\n".intercalate (indent [s!"const {px} = {cv};", s!"return {cb};"]) ++ "\n})()"))
  | .bin op l r => do
    let scalarOf := match typeOf ctx none l with
      | .ok (.scalar s) => (op.scalar? s).map (fun (rt, _) => (s, rt))
      | _ => none
    let (lt, rt) := match scalarOf with
      | some (s, rt) => (Ty.scalar s, rt)
      | none => (Ty.int, Ty.int)
    match op with
    | .add | .sub | .mul => do
      let cl ← compile ctx lt l
      let cr ← compile ctx rt r
      match scalarOf with
      | none => pure s!"({cl} {if op == .add then "+" else if op == .sub then "-" else "*"} {cr})"
      | some (s, _) =>
        let method := match op, s with
          | .add, _ => "add"
          | .sub, .instant => "since"
          | .sub, _ => "sub"
          | _, .duration => "times"
          | _, _ => "mul"
        pure s!"{cl}.{method}({cr})"
    | .lt | .le => do
      let cl ← compile ctx lt l
      let cr ← compile ctx rt r
      match scalarOf with
      | none => pure s!"({cl} {if op == .lt then "<" else "<="} {cr})"
      | some _ => pure s!"$.{if op == .lt then "lt" else "le"}({cl}, {cr})"
    | .and | .or => do
      let cl ← compile ctx .bool l
      let cr ← compile ctx .bool r
      -- JavaScript skips the right side where the left decides. Lean evaluates both, which shows where one calls.
      if r.calls.isEmpty then pure s!"({cl} {if op == .and then "&&" else "||"} {cr})"
      else pure s!"$.{if op == .and then "and" else "or"}({cl}, {cr})"
    | .eq | .ne => do
      let tl ← typed ctx l
      let cl ← compile ctx tl l
      let cr ← compile ctx tl r
      let same := match tl with
        | .bool | .int | .text => s!"({cl} === {cr})"
        | _ => s!"$.equal({cl}, {cr})"
      pure (if op == .eq then same else s!"(!{same})")
    | .concat =>
      match t with
      | .text => do pure s!"({← compile ctx t l} + {← compile ctx t r})"
      | .list _ => do pure s!"[...{← compile ctx t l}, ...{← compile ctx t r}]"
      | .scalar .bytes => do pure s!"$.concatBytes({← compile ctx t l}, {← compile ctx t r})"
      | _ => unsupported s!"++ on {t.show}"
  | .not b => do pure s!"(!{← compile ctx .bool b})"
  | .listOp op xs x body => do
    let et ← match ← typed ctx xs with
      | .list et => pure et
      | other => throw s!"a list operation on {other.show}"
    let cxs ← compile ctx (.list et) xs
    withVar x (fun px => do
      let inner := (x, et) :: ctx
      match op with
      | .map => do
        let bt ← match t with
          | .list bt => pure bt
          | _ => throw s!"map where {t.show} is expected"
        pure s!"{cxs}.map(({px}) => {← compile inner bt body})"
      | .filter => do pure s!"{cxs}.filter(({px}) => {← compile inner .bool body})"
      | .all | .any => do
        let cb ← compile inner .bool body
        -- `every` and `some` stop at the first that decides. Lean asks each, which shows where the test calls.
        if body.calls.isEmpty then pure s!"{cxs}.{if op == .all then "every" else "some"}(({px}) => {cb})"
        else pure s!"$.{if op == .all then "allOf" else "anyOf"}({cxs}, ({px}) => {cb})"
      | .sortBy => do
        let kt ← typed inner body
        pure s!"$.sortBy({cxs}, ({px}) => {← compile inner kt body})")
  | .length xs => do pure s!"BigInt({← compile ctx (← typed ctx xs) xs}.length)"
  | .fold xs init acc x body => do
    let et ← match ← typed ctx xs with
      | .list et => pure et
      | other => throw s!"fold on {other.show}"
    let cxs ← compile ctx (.list et) xs
    let ci ← compile ctx t init
    withVar acc (fun pacc => withVar x (fun px => do
      let cb ← compile ((x, et) :: (acc, t) :: ctx) t body
      pure s!"{cxs}.reduce(({pacc}, {px}) => {cb}, {ci})"))
  | .listLit es =>
    match t with
    | .list et => do
      let cs ← compileAll ctx ((exprsList es).map (fun e => (et, e)))
      pure s!"[{", ".intercalate cs}]"
    | _ => throw s!"a list where {t.show} is expected"
  | .call op args => do
    let ts ← match typeArgs ctx op (some t) [] args with
      | .ok ts => pure ts
      | .error err => throw s!"the generator can't type the arguments of {op.name}: {err}"
    let cs ← compileAll ctx (ts.zip (exprsList args))
    match Op.js op ts with
    | some (.fn name) => pure s!"$.{name}({", ".intercalate cs})"
    | some (.classed of name) => do
      let cls ← match of with
        | .record fs => (classOf (← get).hint fs : M String)
        | _ => unsupported s!"the operation {op.name}, which makes no record"
      pure s!"$.{name}({", ".intercalate ([s!"T.{cls}"] ++ cs)})"
    | some (.rounding name) => do
      let modes ← roundingCases.mapM (fun (c, ct) => do pure s!"{c}: T.{← (caseClass c ct : M String)}")
      pure ("$." ++ name ++ "({ " ++ ", ".intercalate modes ++ " }, " ++ ", ".intercalate cs ++ ")")
    | none => unsupported s!"the operation {op.name} on ({", ".intercalate (ts.map Ty.show)})"
  | .provided name params _ args => do
    let cs ← compileAll ctx ((params.toList.map (·.2)).zip (exprsList args))
    pure s!"provided.{providedFn name}({", ".intercalate cs})"
partial def compileAll (ctx : Ctx) : List (Ty × Expr) → C (List String)
  | [] => pure []
  | (t, e) :: rest => do
    let c ← compile ctx t e
    pure (c :: (← compileAll ctx rest))
partial def compileFields (ctx : Ctx) (fs : Fields) : EFields → C (List (String × String))
  | .nil => pure []
  | .cons n e rest =>
    match fs.find? n with
    | some ft => do
      let c ← compile ctx ft e
      pure ((n, c) :: (← compileFields ctx fs rest))
    | none => throw s!"a record has no field {n}"
end

/-- The scope a function starts with: the flow's names, and every JavaScript name the code may not hide. -/
def Scope.start (hint : String) (names : List (String × String)) : Scope :=
  { names, hint, used := jsKeywords ++ globalNames ++ ["$", "T", "codec", "flow", "run", "input", "output", "provided", "it", "result"] ++ names.map (·.2) }

/-- `e` as JavaScript, where the names of the flow language are those of `names`. -/
def compiled (place hint : String) (names : List (String × String)) (ctx : Ctx) (t : Ty) (e : Expr) : M String :=
  located place (do pure (← (compile ctx t e).run (Scope.start hint names)).1)

end Emit.Js
