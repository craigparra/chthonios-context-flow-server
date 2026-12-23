import Flow.Structure
import Emit.Types
import Emit.PyOps
import Emit.PyProvided
/-!
An expression of the flow language as Python.

The walk carries the type of each expression, as the type checker passes it down, because Python needs a class for
every record and every case. A `let` becomes an assignment and a `fold` a loop, so the walk gives statements to run
first and then an expression. Every name bound in a function is given a Python name nothing else in the function
has, which is what makes it safe to move those statements up.
-/
namespace Emit
open Flow

structure Scope where
  /-- A name of the flow language, to its Python name. The innermost binding is first. -/
  names : List (String × String)
  /-- Every Python name taken in this function. -/
  used : List String
  /-- The functions of `_runtime.py` this code calls. -/
  needs : List String := []
  /-- The Python names the code read. -/
  refs : List String := []
  /-- What a record that has no name yet is named after. -/
  hint : String

abbrev C := StateT Scope M

/-- What a checked flow never holds. Nothing is refused: this says the generator itself is at fault. -/
def unsupported (what : String) : C α :=
  throw s!"flow emit has no Python for {what}, which the checker never lets through: a fault in the generator"

/-- A Python name nothing in the function has. -/
def freshName (wanted : String) : C String := do
  let sc ← get
  let pick := (([wanted] ++ (List.range 1000).map (fun i => s!"{wanted}_{i + 2}")).find? (fun c => !sc.used.contains c)).getD wanted
  set { sc with used := pick :: sc.used }
  pure pick

/-- Runs `k` with `x` bound to a fresh Python name, which it is given. -/
def withVar (x : String) (k : String → C α) : C α := do
  let px ← freshName (snake x)
  let before := (← get).names
  modify (fun sc => { sc with names := (x, px) :: sc.names })
  let a ← k px
  modify (fun sc => { sc with names := before })
  pure a

def typed (ctx : Ctx) (e : Expr) : C Ty :=
  match typeOf ctx none e with
  | .ok t => pure t
  | .error err => throw s!"the generator can't type part of an expression: {err}"

def need (name : String) : C Unit :=
  modify (fun sc => if sc.needs.contains name then sc else { sc with needs := sc.needs ++ [name] })

def exprsList : Exprs → List Expr
  | .nil => []
  | .cons e rest => e :: exprsList rest

def armsList : Arms → List (String × String × Expr)
  | .nil => []
  | .cons tag x body rest => (tag, x, body) :: armsList rest

def binary (l : Code) (op : String) (r : Code) (prec left right : Nat) : Code :=
  { stmts := l.stmts ++ r.stmts, expr := s!"{l.at left} {op} {r.at right}", prec }

/-- A literal of a scalar type. A sized integer is its number, an identifier its text, and bytes are bytes. Any
other is the type's `of`, on the text JSON holds for it. -/
def scalarLiteral (s : Scalar) (v : Value) : Code :=
  match v with
  | .bytes bs => { expr := "b\"" ++ String.join (bs.map (fun b => "\\x" ++ Bytes.toHex [b])) ++ "\"" }
  | .int i => if s.sized then { expr := toString i, prec := if i < 0 then 11 else 15 } else lettered
  | .text t => { expr := pyString t }
  | _ => lettered
where
  lettered : Code :=
    let text := match s.toJson v with
      | .str t => t
      | j => j.compress
    { expr := s!"{s.name}.of({pyString text})" }

mutual
/-- `e`, whose type is `t`, as Python. -/
partial def compile (ctx : Ctx) (t : Ty) (e : Expr) : C Code := do
  match e with
  | .lit (.bool b) => pure { expr := if b then "True" else "False" }
  | .lit (.int i) => pure { expr := toString i, prec := if i < 0 then 11 else 15 }
  | .lit (.text s) => pure { expr := pyString s }
  | .lit _ => unsupported "this literal"
  | .scalar s v => do
    let _ ← (tyName "" (.scalar s) : M String)
    pure (scalarLiteral s v)
  | .var x =>
    match (← get).names.lookup x with
    | some px => do
      modify (fun sc => { sc with refs := px :: sc.refs })
      pure { expr := px }
    | none => throw s!"the name {x} isn't bound here"
  | .field r f => do
    let tr ← typed ctx r
    let c ← compile ctx tr r
    let name := match tr with
      | .record fs => pyField fs f
      | _ => safe f
    pure { c with expr := s!"{c.at 15}.{name}", prec := 15 }
  | .record efs =>
    match t with
    | .record fs => do
      let cls ← classOf (← get).hint fs
      let parts ← compileFields ctx fs efs
      pure { stmts := parts.flatMap (·.2.stmts),
             expr := s!"{cls}({", ".intercalate (parts.map (fun (n, c) => s!"{pyField fs n}={c.expr}"))})" }
    | _ => throw s!"a record where {t.show} is expected"
  | .tag n p =>
    match t.optOf?, t with
    | some inner, _ =>
      if n == "none" then pure { expr := "None" }
      else if noneable inner then do
        -- The some of an optional of an optional: the value inside may itself be None.
        need "Some"
        let c ← compile ctx inner p
        pure { c with expr := s!"Some({c.expr})", prec := 15 }
      else compile ctx inner p
    | none, .union cs =>
      match cs.find? n with
      | some ct => do
        let cls ← caseClass n ct
        if ct == Ty.unit then pure { expr := s!"{cls}()" }
        else do
          let c ← compile ctx ct p
          pure { c with expr := s!"{cls}({c.expr})", prec := 15 }
      | none => throw s!"{t.show} has no case {n}"
    | none, _ => throw s!"the case {n} where {t.show} is expected"
  | .ite c a b => do
    let cc ← compile ctx .bool c
    let ca ← compile ctx t a
    let cb ← compile ctx t b
    if ca.stmts.isEmpty && cb.stmts.isEmpty then
      pure { stmts := cc.stmts, expr := s!"{ca.at 2} if {cc.at 2} else {cb.at 1}", prec := 1 }
    else do
      let r ← freshName "chosen"
      pure { stmts := cc.stmts ++ [s!"if {cc.expr}:"] ++ indent (ca.stmts ++ [s!"{r} = {ca.expr}"])
               ++ ["else:"] ++ indent (cb.stmts ++ [s!"{r} = {cb.expr}"]),
             expr := r }
  | .matchOn subject arms => do
    let ts ← typed ctx subject
    let cs ← compile ctx ts subject
    let r ← freshName "matched"
    -- One arm: the statements that bind its name and give the result.
    let arm := fun (x : String) (ct : Ty) (bind : String → List String) (body : Expr) => do
      if x == "_" then do
        let cb ← compile ctx t body
        pure ("", cb.stmts ++ [s!"{r} = {cb.expr}"])
      else withVar x (fun px => do
        let before := (← get).refs
        modify (fun sc => { sc with refs := [] })
        let cb ← compile ((x, ct) :: ctx) t body
        let read := (← get).refs.contains px
        modify (fun sc => { sc with refs := sc.refs ++ before })
        -- A case that carries nothing binds its name only where the arm reads it.
        let binding ← if ct != Ty.unit then pure (bind px)
          else if read then do pure [s!"{px} = {(← compile ctx Ty.unit (.record .nil)).expr}"]
          else pure []
        pure (px, binding ++ cb.stmts ++ [s!"{r} = {cb.expr}"]))
    match ts.optOf?, ts with
    | some inner, _ => do
      -- An optional is asked whether it is None. It is read twice, so anything but a name is held first.
      let plain := cs.stmts.isEmpty && cs.expr.all (fun ch => ch.isAlphanum || ch == '_' || ch == '.')
      let held ← if plain then pure cs.expr else freshName "subject"
      let before := if plain then cs.stmts else cs.stmts ++ [s!"{held} = {cs.expr}"]
      let noneArm ← match armsList arms |>.find? (·.1 == "none") with
        | some (_, x, body) => arm x Ty.unit (fun _ => []) body
        | none => throw "a match on an optional with no arm for none"
      let someArm ← match armsList arms |>.find? (·.1 == "some") with
        | some (_, x, body) => arm x inner (fun px => [s!"{px} = {held}{if noneable inner then ".value" else ""}"]) body
        | none => throw "a match on an optional with no arm for some"
      pure { stmts := before ++ [s!"if {held} is None:"] ++ indent noneArm.2 ++ ["else:"] ++ indent someArm.2, expr := r }
    | none, .union cases => do
      let mut lines : List String := []
      for (tag, x, body) in armsList arms do
        match cases.find? tag with
        | none => throw s!"{ts.show} has no case {tag}"
        | some ct => do
          let cls ← caseClass tag ct
          if ct == Ty.unit then
            let (_, stmts) ← arm x ct (fun _ => []) body
            lines := lines ++ [s!"case {cls}():"] ++ indent stmts
          else
            let (px, stmts) ← arm x ct (fun _ => []) body
            lines := lines ++ [if px == "" then s!"case {cls}():" else s!"case {cls}(value={px}):"] ++ indent stmts
      pure { stmts := cs.stmts ++ [s!"match {cs.expr}:"] ++ indent lines, expr := r }
    | none, other => throw s!"a match on {other.show}"
  | .letIn x v body => do
    let tv ← typed ctx v
    let cv ← compile ctx tv v
    withVar x (fun px => do
      let cb ← compile ((x, tv) :: ctx) t body
      pure { cb with stmts := cv.stmts ++ [s!"{px} = {cv.expr}"] ++ cb.stmts })
  | .bin op l r => do
    -- An operator whose left operand is a scalar is the scalar's own, as `BinOp.scalar?` types it. The classes of
    -- `_runtime.py` give each the operators Lean gives it, so the Python is written the same either way.
    let (lt, rt) := match typeOf ctx none l with
      | .ok (.scalar s) =>
        match op.scalar? s with
        | some (rt, _) => (Ty.scalar s, rt)
        | none => (Ty.int, Ty.int)
      | _ => (Ty.int, Ty.int)
    match op with
    | .add | .sub => do
      pure (binary (← compile ctx lt l) (if op == .add then "+" else "-") (← compile ctx rt r) 9 9 10)
    | .mul => do pure (binary (← compile ctx lt l) "*" (← compile ctx rt r) 10 10 11)
    | .lt | .le => do
      pure (binary (← compile ctx lt l) (if op == .lt then "<" else "<=") (← compile ctx rt r) 5 6 6)
    | .and => do pure (binary (← compile ctx .bool l) "and" (← compile ctx .bool r) 3 3 4)
    | .or => do pure (binary (← compile ctx .bool l) "or" (← compile ctx .bool r) 2 2 3)
    | .eq | .ne => do
      let tl ← typed ctx l
      let cl ← compile ctx tl l
      let cr ← compile ctx tl r
      -- Python asks whether a value is None with `is`.
      if cr.expr == "None" then pure (binary cl (if op == .eq then "is" else "is not") cr 5 6 6)
      else if cl.expr == "None" then pure (binary cr (if op == .eq then "is" else "is not") cl 5 6 6)
      else pure (binary cl (if op == .eq then "==" else "!=") cr 5 6 6)
    | .concat =>
      match t with
      | .text | .list _ | .scalar .bytes => do pure (binary (← compile ctx t l) "+" (← compile ctx t r) 9 9 10)
      | _ => unsupported s!"++ on {t.show}"
  | .not b => do
    let c ← compile ctx .bool b
    pure { c with expr := s!"not {c.at 4}", prec := 4 }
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
        let cb ← compile inner bt body
        if cb.stmts.isEmpty then pure { stmts := cxs.stmts, expr := s!"[{cb.expr} for {px} in {cxs.at 2}]" }
        else do
          let r ← freshName "mapped"
          pure { stmts := cxs.stmts ++ [s!"{r} = []", s!"for {px} in {cxs.expr}:"]
                   ++ indent (cb.stmts ++ [s!"{r}.append({cb.expr})"]), expr := r }
      | .filter => do
        let cb ← compile inner .bool body
        if cb.stmts.isEmpty then
          pure { stmts := cxs.stmts, expr := s!"[{px} for {px} in {cxs.at 2} if {cb.at 2}]" }
        else do
          let r ← freshName "kept"
          pure { stmts := cxs.stmts ++ [s!"{r} = []", s!"for {px} in {cxs.expr}:"]
                   ++ indent (cb.stmts ++ [s!"if {cb.expr}:"] ++ indent [s!"{r}.append({px})"]), expr := r }
      | .all | .any => do
        let cb ← compile inner .bool body
        let fn := if op == .all then "all" else "any"
        if cb.stmts.isEmpty then pure { stmts := cxs.stmts, expr := s!"{fn}({cb.expr} for {px} in {cxs.at 2})" }
        else do
          let r ← freshName fn
          let joined := if op == .all then s!"{r} = {r} and {cb.at 4}" else s!"{r} = {r} or {cb.at 3}"
          pure { stmts := cxs.stmts ++ [s!"{r} = {if op == .all then "True" else "False"}", s!"for {px} in {cxs.expr}:"]
                   ++ indent (cb.stmts ++ [joined]), expr := r }
      | .sortBy => do
        -- Python's sort keeps the order of equal keys, as Lean's does, and asks only `<` of a key.
        let kt ← typed inner body
        let cb ← compile inner kt body
        if cb.stmts.isEmpty then
          pure { stmts := cxs.stmts, expr := s!"sorted({cxs.expr}, key=lambda {px}: {cb.expr})" }
        else do
          let keys ← freshName "keys"
          let pair ← freshName "pair"
          pure { stmts := cxs.stmts ++ [s!"{keys} = []", s!"for {px} in {cxs.expr}:"]
                   ++ indent (cb.stmts ++ [s!"{keys}.append({cb.expr})"]),
                 expr := s!"[{pair}[1] for {pair} in sorted(zip({keys}, {cxs.expr}), key=lambda {pair}: {pair}[0])]" })
  | .length xs => do
    let c ← compile ctx (← typed ctx xs) xs
    pure { c with expr := s!"len({c.expr})", prec := 15 }
  | .fold xs init acc x body => do
    let et ← match ← typed ctx xs with
      | .list et => pure et
      | other => throw s!"fold on {other.show}"
    let cxs ← compile ctx (.list et) xs
    let ci ← compile ctx t init
    withVar acc (fun pacc => withVar x (fun px => do
      let cb ← compile ((x, et) :: (acc, t) :: ctx) t body
      pure { stmts := cxs.stmts ++ ci.stmts ++ [s!"{pacc} = {ci.expr}", s!"for {px} in {cxs.expr}:"]
               ++ indent (cb.stmts ++ [s!"{pacc} = {cb.expr}"]),
             expr := pacc }))
  | .listLit es =>
    match t with
    | .list et => do
      let cs ← compileAll ctx ((exprsList es).map (fun e => (et, e)))
      pure { stmts := cs.flatMap (·.stmts), expr := s!"[{", ".intercalate (cs.map (·.expr))}]" }
    | _ => throw s!"a list where {t.show} is expected"
  | .call op args => do
    let ts ← match typeArgs ctx op (some t) [] args with
      | .ok ts => pure ts
      | .error err => throw s!"the generator can't type the arguments of {op.name}: {err}"
    let cs ← compileAll ctx (ts.zip (exprsList args))
    match Op.python op ts cs with
    | some (.inline render) => pure { render cs with stmts := cs.flatMap (·.stmts) }
    | some (.classed of render) => do
      let cls ← (tyName (← get).hint of : M String)
      pure { render cls cs with stmts := cs.flatMap (·.stmts) }
    | some (.runtime name) => do
      need name
      pure { stmts := cs.flatMap (·.stmts), expr := s!"{name}({", ".intercalate (cs.map (·.expr))})" }
    | none => unsupported s!"the operation {op.name} on ({", ".intercalate (ts.map Ty.show)})"
  | .provided name params _ args => do
    -- A call is a statement of its own, where Lean makes it: Python can then neither skip it nor make it early.
    let cs ← compileAll ctx ((params.toList.map (·.2)).zip (exprsList args))
    let r ← freshName "answer"
    pure { stmts := cs.flatMap (·.stmts) ++ [s!"{r} = provided.{providedFn name}({", ".intercalate (cs.map (·.expr))})"], expr := r }
partial def compileAll (ctx : Ctx) : List (Ty × Expr) → C (List Code)
  | [] => pure []
  | (t, e) :: rest => do
    let c ← compile ctx t e
    pure (c :: (← compileAll ctx rest))
partial def compileFields (ctx : Ctx) (fs : Fields) : EFields → C (List (String × Code))
  | .nil => pure []
  | .cons n e rest =>
    match fs.find? n with
    | some ft => do
      let c ← compile ctx ft e
      pure ((n, c) :: (← compileFields ctx fs rest))
    | none => throw s!"a record has no field {n}"
end

/-- The scope a function starts with: the flow's names, and every Python name the module already has. -/
def Scope.start (nm : Named) (f : Flow) (n : Node) (names : List (String × String)) : Scope :=
  { names, hint := camel n.name ++ "Record",
    used := pyKeywords ++ pyBuiltins ++ runtimeNames ++ nm.used ++ f.nodes.map nodeFn ++ names.map (·.2) }

/-- Whether any of the expressions calls a provided interface. -/
def callsAny (es : List Expr) : Bool := es.any (fun e => !e.calls.isEmpty)

/-- The last parameter of a function whose code calls a provided interface. -/
def takesProvided (es : List Expr) : String := if callsAny es then ", provided: Provided" else ""

/-- The last argument for such a function, from `_at_<node>`. -/
def givesProvided (es : List Expr) : String := if callsAny es then ", state.provided" else ""

/-- A function node as a Python function: its lines, and the runtime functions it calls. -/
def nodeFunction (f : Flow) (n : Node) : M (List String × List String) := do
  let tr ← match n.kind, n.transform with
    | .function, some tr => pure tr
    | _, _ => throw s!"the node {n.name} isn't a function"
  let inT ← tyName (inputHint n) n.inTy
  let outT ← tyName (outputHint n) (.union n.outW)
  let (c, sc) ← located s!"flow {f.name}, node {n.name}"
    ((compile (nodeCtx n) (.union n.outW) tr).run (Scope.start (← get) f n [("in", "input")]))
  pure ([s!"def {nodeFn n}(input: {inT}{takesProvided [tr]}) -> {outT}:"] ++ indent (c.stmts ++ [s!"return {c.expr}"]), sc.needs)

end Emit
