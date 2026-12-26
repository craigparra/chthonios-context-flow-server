import Flow.Structure
import Emit.Graph
import Emit.Rs.Types
import Emit.Rs.Ops
/-!
An expression of the flow language as Rust.

The walk carries the type of each expression, as the type checker passes it down, because Rust needs a type for
every record and every case. A `let` becomes a binding and a `fold` a loop, so the walk gives statements to run
first and then an expression. Every name bound in a function is given a Rust name nothing else in the function has,
which is what makes it safe to move those statements up. A call of a provided interface is a statement of its own,
where Lean makes it, and leaves the function when the interface has no answer.
-/
namespace Emit.Rs
open Flow

/-- What an expression's Rust is: a value of its own, a place that holds one, or a reference to one. -/
inductive Kind where
  | temp | place | ref
  deriving DecidableEq

structure Code where
  stmts : List String := []
  expr : String
  kind : Kind := .temp

/-- Whether Rust copies a value of the type. -/
def copies : Ty → Bool
  | .bool => true
  | .scalar s => scalarCopies s
  | _ => false

/-- The expression as a value of its own. -/
def Code.owned (c : Code) (t : Ty) : String :=
  match c.kind with
  | .temp => c.expr
  | .place => if copies t then c.expr else c.expr ++ ".clone()"
  | .ref => if copies t then s!"(*{c.expr})" else c.expr ++ ".clone()"

/-- The expression as a reference. -/
def Code.borrowed (c : Code) : String :=
  match c.kind with
  | .ref => c.expr
  | _ => "&" ++ c.expr

structure Scope where
  /-- A name of the flow language, to its Rust. The innermost binding is first. -/
  names : List (String × Code)
  /-- Every Rust name taken in this function. -/
  used : List String
  /-- What a record that has no name yet is named after. -/
  hint : String

abbrev C := StateT Scope M

/-- What a checked flow never holds. Nothing is refused: this says the generator itself is at fault. -/
def unsupported (what : String) : C α :=
  throw s!"flow emit has no Rust for {what}, which the checker never lets through: a fault in the generator"

/-- A Rust name nothing in the function has. -/
def freshName (wanted : String) : C String := do
  let sc ← get
  let pick := (([wanted] ++ (List.range 1000).map (fun i => s!"{wanted}_{i + 2}")).find? (fun c => !sc.used.contains c)).getD wanted
  set { sc with used := pick :: sc.used }
  pure pick

/-- Runs `k` with `x` bound to a fresh Rust name, which it is given, as a place or a reference. -/
def withVar (x : String) (kind : Kind) (k : String → C α) : C α := do
  let px ← if x == "_" then pure "_" else freshName ("v_" ++ snake x)
  let before := (← get).names
  modify (fun sc => { sc with names := (x, { expr := px, kind }) :: sc.names })
  let a ← k px
  modify (fun sc => { sc with names := before })
  pure a

/-- Runs `k` with `x` standing for the empty record. -/
def withUnit (x : String) (k : C α) : C α := do
  let before := (← get).names
  modify (fun sc => { sc with names := (x, { expr := "rt::Unit" }) :: sc.names })
  let a ← k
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

/-- The method of `Provided` for an interface. -/
def providedFn (name : String) : String := ident (snake name)

def typeOfC (hint : String) (t : Ty) : C String := (tyName hint t : M String)

mutual
/-- `e`, whose type is `t`, as Rust. -/
partial def compile (ctx : Ctx) (t : Ty) (e : Expr) : C Code := do
  match e with
  | .lit (.bool b) => pure { expr := if b then "true" else "false" }
  | .lit (.int i) =>
    match t with
    | .scalar s =>
      match scalarLiteral s (.int i) with
      | some lit => pure { expr := lit }
      | none => unsupported s!"the number {i} as {t.show}"
    | _ => pure { expr := intLiteral i }
  | .lit (.text s) => pure { expr := s!"String::from({rsString s})" }
  | .lit _ => unsupported "this literal"
  | .scalar s v =>
    match scalarLiteral s v with
    | some lit => pure { expr := lit }
    | none => unsupported s!"this literal of {s.name}"
  | .var x =>
    match (← get).names.lookup x with
    | some c => pure c
    | none => throw s!"the name {x} isn't bound here"
  | .field r f => do
    let tr ← typed ctx r
    let c ← compile ctx tr r
    let name ← match tr with
      | .record fs => pure (if shapeOf fs == .named then rsField fs f else f)
      | _ => unsupported s!"a field of {tr.show}"
    pure { c with expr := s!"{c.expr}.{name}", kind := if c.kind == .temp then .temp else .place }
  | .record efs =>
    match t with
    | .record fs => do
      let parts ← compileFields ctx fs efs
      let stmts := parts.flatMap (·.2.2.stmts)
      let given := fun (names : String → String) =>
        ", ".intercalate (parts.map (fun (n, ft, c) => s!"{names n}: {c.owned ft}"))
      match shapeOf fs with
      | .unit => pure { stmts, expr := "rt::Unit" }
      | .entry _ _ => pure { stmts, expr := "rt::Entry { " ++ given id ++ " }" }
      | .pair _ _ => pure { stmts, expr := "rt::Pair { " ++ given id ++ " }" }
      | .named => do
        let cls ← typeOfC (← get).hint t
        pure { stmts, expr := cls ++ " { " ++ given (rsField fs) ++ " }" }
    | _ => throw s!"a record where {t.show} is expected"
  | .tag n p =>
    match t with
    | .union cs =>
      match cs.find? n with
      | some ct =>
        if ct == Ty.unit then do pure { expr := ← (caseOf (← get).hint cs n none : M String) }
        else do
          let c ← compile ctx ct p
          pure { stmts := c.stmts, expr := ← (caseOf (← get).hint cs n (some (c.owned ct)) : M String) }
      | none => throw s!"{t.show} has no case {n}"
    | _ => throw s!"the case {n} where {t.show} is expected"
  | .ite c a b => do
    let cc ← compile ctx .bool c
    let ca ← compile ctx t a
    let cb ← compile ctx t b
    if ca.stmts.isEmpty && cb.stmts.isEmpty then
      pure { stmts := cc.stmts, expr := "(if (" ++ cc.owned .bool ++ ") { " ++ ca.owned t ++ " } else { " ++ cb.owned t ++ " })" }
    else do
      let r ← freshName "chosen"
      pure { stmts := cc.stmts ++ [s!"let {r};", "if (" ++ cc.owned .bool ++ ") {"] ++ indent (ca.stmts ++ [s!"{r} = {ca.owned t};"])
               ++ ["} else {"] ++ indent (cb.stmts ++ [s!"{r} = {cb.owned t};"]) ++ ["}"],
             expr := r }
  | .matchOn subject arms => do
    let ts ← typed ctx subject
    let cs ← compile ctx ts subject
    let r ← freshName "matched"
    match ts with
    | .union cases => do
      let mut lines : List String := []
      for (tag, x, body) in armsList arms do
        match cases.find? tag with
        | none => throw s!"{ts.show} has no case {tag}"
        | some ct =>
          if ct == Ty.unit then
            let cb ← withUnit x (compile ((x, ct) :: ctx) t body)
            let pattern ← (casePattern (← get).hint cases tag "_" : M String)
            lines := lines ++ [pattern ++ " => {"] ++ indent (cb.stmts ++ [s!"{r} = {cb.owned t};"]) ++ ["}"]
          else
            let (px, cb) ← withVar x .ref (fun px => do pure (px, ← compile ((x, ct) :: ctx) t body))
            let pattern ← (casePattern (← get).hint cases tag px : M String)
            lines := lines ++ [pattern ++ " => {"] ++ indent (cb.stmts ++ [s!"{r} = {cb.owned t};"]) ++ ["}"]
      pure { stmts := cs.stmts ++ [s!"let {r};", s!"match ({cs.borrowed}) " ++ "{"] ++ indent lines ++ ["}"], expr := r }
    | other => throw s!"a match on {other.show}"
  | .letIn x v body => do
    let tv ← typed ctx v
    let cv ← compile ctx tv v
    withVar x .place (fun px => do
      let cb ← compile ((x, tv) :: ctx) t body
      pure { cb with stmts := cv.stmts ++ [s!"let {px} = {cv.owned tv};"] ++ cb.stmts })
  | .bin op l r => do
    let scalar : Option (Scalar × Ty) := match typeOf ctx none l with
      | .ok (.scalar s) => (op.scalar? s).map (fun (p : Ty × Ty) => (s, p.1))
      | _ => none
    let both : Ty → Ty → C (Code × Code) := fun leftT rightT => do
      let cl ← compile ctx leftT l
      let cr ← compile ctx rightT r
      pure (cl, cr)
    match op, scalar with
    | .and, _ | .or, _ => do
      let (cl, cr) ← both .bool .bool
      pure { stmts := cl.stmts ++ cr.stmts, expr := s!"({cl.owned .bool} {if op == BinOp.and then "&" else "|"} {cr.owned .bool})" }
    | .eq, _ | .ne, _ => do
      let tl ← typed ctx l
      let (cl, cr) ← both tl tl
      pure { stmts := cl.stmts ++ cr.stmts, expr := s!"({cl.borrowed} {if op == BinOp.eq then "==" else "!="} {cr.borrowed})" }
    | .concat, _ => do
      let fn ← match t with
        | .text => pure "text_concat"
        | .list _ => pure "list_concat"
        | .scalar .bytes => pure "bytes_concat"
        | _ => unsupported s!"++ on {t.show}"
      let (cl, cr) ← both t t
      pure { stmts := cl.stmts ++ cr.stmts, expr := s!"ops::{fn}({cl.borrowed}, {cr.borrowed})" }
    | _, some (s, rightT) => do
      let fn ← match scalarOp op s with
        | some fn => pure fn
        | none => unsupported s!"{op.show} on {s.name}"
      let (cl, cr) ← both (.scalar s) rightT
      pure { stmts := cl.stmts ++ cr.stmts, expr := s!"ops::{fn}({cl.borrowed}, {cr.borrowed})" }
    | _, none => do
      let (cl, cr) ← both .int .int
      let stmts := cl.stmts ++ cr.stmts
      match op with
      | .add => pure { stmts, expr := s!"({cl.borrowed} + {cr.borrowed})" }
      | .sub => pure { stmts, expr := s!"({cl.borrowed} - {cr.borrowed})" }
      | .mul => pure { stmts, expr := s!"({cl.borrowed} * {cr.borrowed})" }
      | .lt => pure { stmts, expr := s!"ops::lt({cl.borrowed}, {cr.borrowed})" }
      | _ => pure { stmts, expr := s!"ops::le({cl.borrowed}, {cr.borrowed})" }
  | .not b => do
    let c ← compile ctx .bool b
    pure { stmts := c.stmts, expr := s!"(!{c.owned .bool})" }
  | .listOp op xs x body => do
    let et ← match ← typed ctx xs with
      | .list et => pure et
      | other => throw s!"a list operation on {other.show}"
    let cxs ← compile ctx (.list et) xs
    let inner := (x, et) :: ctx
    match op with
    | .map => do
      let bt ← match t with
        | .list bt => pure bt
        | _ => throw s!"map where {t.show} is expected"
      let r ← freshName "mapped"
      let (px, cb) ← withVar x .ref (fun px => do pure (px, ← compile inner bt body))
      pure { stmts := cxs.stmts ++ [s!"let mut {r}: {← typeOfC (← get).hint t} = Vec::new();", s!"for {px} in ({cxs.borrowed}).iter() " ++ "{"]
               ++ indent (cb.stmts ++ [s!"{r}.push({cb.owned bt});"]) ++ ["}"], expr := r }
    | .filter => do
      let r ← freshName "kept"
      let (px, cb) ← withVar x .ref (fun px => do pure (px, ← compile inner .bool body))
      let px' ← if px == "_" then freshName "item" else pure px
      let cb' := if px == "_" then cb else cb
      pure { stmts := cxs.stmts ++ [s!"let mut {r}: {← typeOfC (← get).hint t} = Vec::new();", s!"for {px'} in ({cxs.borrowed}).iter() " ++ "{"]
               ++ indent (cb'.stmts ++ ["if (" ++ cb'.owned .bool ++ ") {", s!"    {r}.push({px'}.clone());", "}"]) ++ ["}"], expr := r }
    | .all | .any => do
      let r ← freshName (if op == .all then "all" else "any")
      let (px, cb) ← withVar x .ref (fun px => do pure (px, ← compile inner .bool body))
      pure { stmts := cxs.stmts ++ [s!"let mut {r} = {if op == .all then "true" else "false"};", s!"for {px} in ({cxs.borrowed}).iter() " ++ "{"]
               ++ indent (cb.stmts ++ [s!"{r} = {r} {if op == .all then "&" else "|"} {cb.owned .bool};"]) ++ ["}"], expr := r }
    | .sortBy => do
      let kt ← typed inner body
      let list ← freshName "list"
      let keys ← freshName "keys"
      let (px, cb) ← withVar x .ref (fun px => do pure (px, ← compile inner kt body))
      pure { stmts := cxs.stmts ++ [s!"let {list} = {cxs.borrowed};", s!"let mut {keys}: Vec<{← typeOfC (← get).hint kt}> = Vec::new();",
                 s!"for {px} in {list}.iter() " ++ "{"] ++ indent (cb.stmts ++ [s!"{keys}.push({cb.owned kt});"]) ++ ["}"],
             expr := s!"ops::sort_by_keys({list}, &{keys})" }
  | .length xs => do
    let c ← compile ctx (← typed ctx xs) xs
    pure { stmts := c.stmts, expr := s!"ops::length({c.borrowed})" }
  | .fold xs init acc x body => do
    let et ← match ← typed ctx xs with
      | .list et => pure et
      | other => throw s!"fold on {other.show}"
    let cxs ← compile ctx (.list et) xs
    let ci ← compile ctx t init
    withVar acc .place (fun pacc => do
      let pacc' ← if pacc == "_" then freshName "acc" else pure pacc
      let (px, cb) ← withVar x .ref (fun px => do pure (px, ← compile ((x, et) :: (acc, t) :: ctx) t body))
      pure { stmts := cxs.stmts ++ ci.stmts ++ [s!"let mut {pacc'}: {← typeOfC (← get).hint t} = {ci.owned t};", s!"for {px} in ({cxs.borrowed}).iter() " ++ "{"]
               ++ indent (cb.stmts ++ [s!"{pacc'} = {cb.owned t};"]) ++ ["}"],
             expr := pacc' })
  | .listLit es =>
    match t with
    | .list et => do
      let cs ← compileAll ctx ((exprsList es).map (fun e => (et, e)))
      let stmts := cs.flatMap (·.stmts)
      if cs.isEmpty then pure { stmts, expr := s!"Vec::<{← typeOfC (← get).hint et}>::new()" }
      else pure { stmts, expr := s!"vec![{", ".intercalate (cs.map (·.owned et))}]" }
    | _ => throw s!"a list where {t.show} is expected"
  | .call op args => do
    let ts ← match typeArgs ctx op (some t) [] args with
      | .ok ts => pure ts
      | .error err => throw s!"the generator can't type the arguments of {op.name}: {err}"
    let cs ← compileAll ctx (ts.zip (exprsList args))
    match opFn op ts with
    | some fn => pure { stmts := cs.flatMap (·.stmts), expr := s!"ops::{fn}({", ".intercalate (cs.map (·.borrowed))})" }
    | none => unsupported s!"the operation {op.name} on ({", ".intercalate (ts.map Ty.show)})"
  | .provided name params _ args => do
    let pts := params.toList
    let cs ← compileAll ctx ((pts.map (·.2)).zip (exprsList args))
    let mut stmts := cs.flatMap (·.stmts)
    let mut held : List String := []
    let mut given : List String := []
    for ((p, pt), c) in pts.zip cs do
      let a ← freshName "arg"
      stmts := stmts ++ [s!"let {a} = {c.owned pt};"]
      given := given ++ [s!"&{a}"]
      held := held ++ [s!"({rsString p}, Held::{← (heldOf (camel name ++ camel p) pt : M String)}({a}))"]
    let r ← freshName "answer"
    pure { stmts := stmts ++ [s!"let {r} = match cx.provided.{providedFn name}({", ".intercalate given}) " ++ "{",
             "    Some(answer) => answer,",
             s!"    None => return Err(NoAnswer " ++ "{ interface: " ++ rsString name ++ s!", arguments: vec![{", ".intercalate held}] " ++ "}),",
             "};"], expr := r }
partial def compileAll (ctx : Ctx) : List (Ty × Expr) → C (List Code)
  | [] => pure []
  | (t, e) :: rest => do
    let c ← compile ctx t e
    pure (c :: (← compileAll ctx rest))
partial def compileFields (ctx : Ctx) (fs : Fields) : EFields → C (List (String × Ty × Code))
  | .nil => pure []
  | .cons n e rest =>
    match fs.find? n with
    | some ft => do
      let c ← compile ctx ft e
      pure ((n, ft, c) :: (← compileFields ctx fs rest))
    | none => throw s!"a record has no field {n}"
end

/-- The scope a function starts with: the flow's names, each as the Rust that holds it. -/
def Scope.start (n : Node) (names : List (String × Code)) : Scope :=
  { names, hint := camel n.name ++ "Record",
    used := rsKeywords ++ ["cx", "output", "input", "edges", "rest", "answer", "item", "next", "results", "at", "value"] ++ names.map (·.2.expr) }

/-- The lines of a function that gives `e`, whose type is `t`: the statements, then the value as `Ok`. -/
def bodyOf (f : Flow) (n : Node) (place : String) (ctx : Ctx) (t : Ty) (e : Expr) (names : List (String × Code)) : M (List String) := do
  let (c, _) ← located s!"flow {f.name}, {place}" ((compile ctx t e).run (Scope.start n names))
  pure (c.stmts ++ [s!"Ok({c.owned t})"])

end Emit.Rs
