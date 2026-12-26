import Flow.Structure
import Flow.Json
import Flow.Bytes
import Emit.Java.Types
import Emit.Graph
import Emit.Java.Ops
import Emit.Java.Library
/-!
An expression of the flow language as Java.

The walk carries the type of each expression, as the type checker passes it down, because Java needs a class for
every record and every case, and a type for every variable. A `let` becomes a variable, a `fold` a loop and a `match`
a `switch`, so the walk gives statements to run first and then an expression. Every name bound in a method is given a
Java name nothing else in the method has, which is what makes it safe to move those statements up, and what Java
asks of a variable inside a block.
-/
namespace Emit.Java
open Flow

structure Scope where
  /-- A name of the flow language, to its Java name. The innermost binding is first. -/
  names : List (String × String)
  /-- Every Java name taken in this method. -/
  used : List String
  /-- The Java names the code read. -/
  refs : List String := []
  /-- What a record that has no name yet is named after. -/
  hint : String

abbrev C := StateT Scope M

/-- What a checked flow never holds. Nothing is refused: this says the generator itself is at fault. -/
def unsupported (what : String) : C α :=
  throw s!"flow emit has no Java for {what}, which the checker never lets through: a fault in the generator"

/-- A Java name nothing in the method has. -/
def freshName (wanted : String) : C String := do
  let sc ← get
  let pick := (([wanted] ++ (List.range 1000).map (fun i => s!"{wanted}{i + 2}")).find? (fun c => !sc.used.contains c)).getD wanted
  set { sc with used := pick :: sc.used }
  pure pick

/-- Runs `k` with `x` bound to a fresh Java name, which it is given. -/
def withVar (x : String) (k : String → C α) : C α := do
  let px ← freshName (safe (memberCase x))
  let before := (← get).names
  modify (fun sc => { sc with names := (x, px) :: sc.names })
  let a ← k px
  modify (fun sc => { sc with names := before })
  pure a

def typed (ctx : Ctx) (e : Expr) : C Ty :=
  match typeOf ctx none e with
  | .ok t => pure t
  | .error err => throw s!"the generator can't type part of an expression: {err}"

/-- The Java type of `t`, a class it has no name for yet being named after the method's hint. -/
def javaType (t : Ty) : C String := do tyName (← get).hint t

def exprsList : Exprs → List Expr
  | .nil => []
  | .cons e rest => e :: exprsList rest

def armsList : Arms → List (String × String × Expr)
  | .nil => []
  | .cons tag x body rest => (tag, x, body) :: armsList rest

def binary (l : Code) (op : String) (r : Code) (prec left right : Nat) : Code :=
  { stmts := l.stmts ++ r.stmts, expr := s!"{l.at left} {op} {r.at right}", prec }

/-- A call of a method of the left operand on the right one. -/
def method (l : Code) (m : String) (r : Code) : Code :=
  { stmts := l.stmts ++ r.stmts, expr := s!"{l.at 15}.{m}({r.expr})" }

/-- A literal of a scalar type: what the type's row gives for the text JSON holds for the value. -/
def scalarLiteral (s : Scalar) (v : Value) : C Code := do
  let _ ← javaType (.scalar s)
  let text := match v, s.toJson v with
    | .bytes bs, _ => Bytes.toHex bs
    | _, .str t => t
    | _, j => j.compress
  match scalarRow? s with
  | some row => pure { expr := row.literal text, prec := if (row.literal text).startsWith "-" then 14 else 15 }
  | none => unsupported s!"a literal of {s.name}"

/-- The operator for `<` or `<=` on the Java of two values of the type. A float is compared in the total order of
its bits, and everything else by `compareTo`, which Java's own types and the runtime's give the order Lean has. -/
def ordered (t : Ty) (strict : Bool) (l r : Code) : Code :=
  let sign := if strict then "<" else "<="
  match t with
  | .scalar .float64 | .scalar .float32 =>
    { stmts := l.stmts ++ r.stmts, expr := s!"Order.compare({l.expr}, {r.expr}) {sign} 0", prec := 9 }
  | _ => { stmts := l.stmts ++ r.stmts, expr := s!"{l.at 15}.compareTo({r.expr}) {sign} 0", prec := 9 }

mutual
/-- `e`, whose type is `t`, as Java. -/
partial def compile (ctx : Ctx) (t : Ty) (e : Expr) : C Code := do
  match e with
  | .lit (.bool b) => pure { expr := if b then "true" else "false" }
  | .lit (.int i) => pure { expr := intLiteral i }
  | .lit (.text s) => pure { expr := javaString s }
  | .lit _ => unsupported "this literal"
  | .scalar s v => scalarLiteral s v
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
      | .record fs => javaField fs f
      | _ => safe (memberCase f)
    pure { c with expr := s!"{c.at 15}.{name}()", prec := 15 }
  | .record efs =>
    match t with
    | .record fs => do
      let cls ← classOf (← get).hint fs
      let parts ← compileFields ctx fs efs
      -- The statements run in the order the fields were written, and the values are given in the record's order.
      let args := fs.names.filterMap (fun n => (parts.lookup n).map (·.expr))
      pure { stmts := parts.flatMap (·.2.stmts), expr := s!"new {cls}({", ".intercalate args})" }
    | _ => throw s!"a record where {t.show} is expected"
  | .tag n p =>
    match t.optOf?, t with
    | some inner, _ => do
      let it ← javaType inner
      if n == "none" then pure { expr := s!"Optional.<{it}>empty()" }
      else do
        let c ← compile ctx inner p
        pure { c with expr := s!"Optional.<{it}>of({c.expr})", prec := 15 }
    | none, .union cs =>
      match cs.find? n with
      | some ct => do
        let _ ← javaType t
        let cls ← caseClass n ct
        if ct == Ty.unit then pure { expr := s!"new {cls}()" }
        else do
          let c ← compile ctx ct p
          pure { c with expr := s!"new {cls}({c.expr})", prec := 15 }
      | none => throw s!"{t.show} has no case {n}"
    | none, _ => throw s!"the case {n} where {t.show} is expected"
  | .ite c a b => do
    let cc ← compile ctx .bool c
    let ca ← compile ctx t a
    let cb ← compile ctx t b
    if ca.stmts.isEmpty && cb.stmts.isEmpty then
      pure { stmts := cc.stmts, expr := s!"{cc.at 3} ? {ca.at 3} : {cb.at 2}", prec := 2 }
    else do
      let r ← freshName "chosen"
      pure { stmts := cc.stmts ++ [s!"{← javaType t} {r};", s!"if ({cc.expr}) " ++ "{"] ++ indent (ca.stmts ++ [s!"{r} = {ca.expr};"])
               ++ ["} else {"] ++ indent (cb.stmts ++ [s!"{r} = {cb.expr};"]) ++ ["}"],
             expr := r }
  | .matchOn subject arms => do
    let ts ← typed ctx subject
    let cs ← compile ctx ts subject
    let r ← freshName "matched"
    let rt ← javaType t
    -- One arm: the Java name its payload has, and the statements that give the result. A case that carries nothing
    -- binds its name only where the arm reads it.
    let arm := fun (x : String) (ct : Ty) (body : Expr) => do
      if x == "_" then do
        let cb ← compile ctx t body
        pure ("", cb.stmts ++ [s!"{r} = {cb.expr};"])
      else withVar x (fun px => do
        let before := (← get).refs
        modify (fun sc => { sc with refs := [] })
        let cb ← compile ((x, ct) :: ctx) t body
        let read := (← get).refs.contains px
        modify (fun sc => { sc with refs := sc.refs ++ before })
        let unit ← if ct == Ty.unit && read then do
            pure [s!"{← javaType Ty.unit} {px} = {(← compile ctx Ty.unit (.record .nil)).expr};"]
          else pure []
        pure (if ct == Ty.unit then "" else px, unit ++ cb.stmts ++ [s!"{r} = {cb.expr};"]))
    -- The subject is read more than once, so anything but a name is held first.
    let held ← if cs.plain then pure cs.expr else freshName "subject"
    let subjectT ← javaType ts
    let before := if cs.plain then cs.stmts else cs.stmts ++ [s!"{subjectT} {held} = {cs.expr};"]
    match ts.optOf?, ts with
    | some inner, _ => do
      let noneArm ← match armsList arms |>.find? (·.1 == "none") with
        | some (_, x, body) => arm x Ty.unit body
        | none => throw "a match on an optional with no arm for none"
      let someArm ← match armsList arms |>.find? (·.1 == "some") with
        | some (_, x, body) => arm x inner body
        | none => throw "a match on an optional with no arm for some"
      let bind ← if someArm.1 == "" then pure [] else do pure [s!"{← javaType inner} {someArm.1} = {held}.get();"]
      pure { stmts := before ++ [s!"{rt} {r};", s!"if ({held}.isEmpty()) " ++ "{"] ++ indent noneArm.2 ++ ["} else {"]
               ++ indent (bind ++ someArm.2) ++ ["}"], expr := r }
    | none, .union cases => do
      let mut blocks : List (String × List String) := []
      for (tag, x, body) in armsList arms do
        match cases.find? tag with
        | none => throw s!"{ts.show} has no case {tag}"
        | some ct => do
          let cls ← caseClass tag ct
          let (px, stmts) ← arm x ct body
          let carried := if cases.toList.length == 1 then s!"{held}.value()" else s!"(({cls}) {held}).value()"
          let bind ← if px == "" then pure [] else do pure [s!"{← componentType (cls ++ "Value") ct} {px} = {carried};"]
          blocks := blocks ++ [(cls, bind ++ stmts)]
      match cases.toList, blocks with
      | [_], [(_, stmts)] => pure { stmts := before ++ [s!"{rt} {r};"] ++ stmts, expr := r }
      | _, _ => do
        let chain := (blocks.zipIdx.flatMap (fun ((cls, stmts), i) =>
          [s!"{if i == 0 then "" else "} else "}if ({held} instanceof {cls}) " ++ "{"] ++ indent stmts))
        pure { stmts := before ++ [s!"{rt} {r};"] ++ chain ++ ["} else {",
                 s!"    throw new IllegalStateException(\"no arm for \" + {held});", "}"], expr := r }
    | none, other => throw s!"a match on {other.show}"
  | .letIn x v body => do
    let tv ← typed ctx v
    let cv ← compile ctx tv v
    let jt ← javaType tv
    withVar x (fun px => do
      let cb ← compile ((x, tv) :: ctx) t body
      pure { cb with stmts := cv.stmts ++ [s!"{jt} {px} = {cv.expr};"] ++ cb.stmts })
  | .bin op l r => do
    -- An operator whose left operand is a scalar is the scalar's own, as `BinOp.scalar?` types it.
    let (lt, rt) := match typeOf ctx none l with
      | .ok (.scalar s) =>
        match op.scalar? s with
        | some (rt, _) => (Ty.scalar s, rt)
        | none => (Ty.int, Ty.int)
      | _ => (Ty.int, Ty.int)
    match op with
    | .add => do pure (method (← compile ctx lt l) "add" (← compile ctx rt r))
    | .sub => do
      let cl ← compile ctx lt l
      let cr ← compile ctx rt r
      -- One instant less another is the length of time between them.
      if lt == .scalar .instant then pure { stmts := cl.stmts ++ cr.stmts, expr := s!"Duration.between({cr.expr}, {cl.expr})" }
      else pure (method cl "subtract" cr)
    | .mul => do pure (method (← compile ctx lt l) "multiply" (← compile ctx rt r))
    | .lt | .le => do pure (ordered lt (op == .lt) (← compile ctx lt l) (← compile ctx rt r))
    | .and => do pure (binary (← compile ctx .bool l) "&&" (← compile ctx .bool r) 4 4 5)
    | .or => do pure (binary (← compile ctx .bool l) "||" (← compile ctx .bool r) 3 3 4)
    | .eq | .ne => do
      let tl ← typed ctx l
      let cl ← compile ctx tl l
      let cr ← compile ctx tl r
      let same : Code := { stmts := cl.stmts ++ cr.stmts, expr := s!"Objects.equals({cl.expr}, {cr.expr})" }
      pure (if op == .eq then same else { same with expr := "!" ++ same.expr, prec := 14 })
    | .concat =>
      match t with
      | .text => do pure (binary (← compile ctx t l) "+" (← compile ctx t r) 11 11 12)
      | .list _ | .scalar .bytes => do
        let cl ← compile ctx t l
        let cr ← compile ctx t r
        pure { stmts := cl.stmts ++ cr.stmts, expr := s!"Ops.concat({cl.expr}, {cr.expr})" }
      | _ => unsupported s!"++ on {t.show}"
  | .not b => do
    let c ← compile ctx .bool b
    pure { c with expr := s!"!{c.at 14}", prec := 14 }
  | .listOp op xs x body => do
    let et ← match ← typed ctx xs with
      | .list et => pure et
      | other => throw s!"a list operation on {other.show}"
    let cxs ← compile ctx (.list et) xs
    let jet ← javaType et
    withVar x (fun px => do
      let inner := (x, et) :: ctx
      let loop := fun (body : List String) => [s!"for ({jet} {px} : {cxs.expr}) " ++ "{"] ++ indent body ++ ["}"]
      match op with
      | .map => do
        let bt ← match t with
          | .list bt => pure bt
          | _ => throw s!"map where {t.show} is expected"
        let cb ← compile inner bt body
        let r ← freshName "mapped"
        pure { stmts := cxs.stmts ++ [s!"List<{← javaType bt}> {r} = new ArrayList<>();"] ++ loop (cb.stmts ++ [s!"{r}.add({cb.expr});"]),
               expr := s!"List.copyOf({r})" }
      | .filter => do
        let cb ← compile inner .bool body
        let r ← freshName "kept"
        pure { stmts := cxs.stmts ++ [s!"List<{jet}> {r} = new ArrayList<>();"]
                 ++ loop (cb.stmts ++ [s!"if ({cb.expr}) " ++ "{", s!"    {r}.add({px});", "}"]),
               expr := s!"List.copyOf({r})" }
      | .all | .any => do
        let cb ← compile inner .bool body
        let r ← freshName (if op == .all then "all" else "any")
        let joined := if op == .all then s!"{r} = {r} && {cb.at 5};" else s!"{r} = {r} || {cb.at 4};"
        pure { stmts := cxs.stmts ++ [s!"boolean {r} = {if op == .all then "true" else "false"};"] ++ loop (cb.stmts ++ [joined]),
               expr := r }
      | .sortBy => do
        -- The runtime's sort keeps the order of equal keys, as Lean's does.
        let kt ← typed inner body
        let cb ← compile inner kt body
        let keys ← freshName "keys"
        let items ← if cxs.plain then pure cxs.expr else freshName "items"
        let held := if cxs.plain then [] else [s!"List<{jet}> {items} = {cxs.expr};"]
        pure { stmts := cxs.stmts ++ held ++ [s!"List<{← javaType kt}> {keys} = new ArrayList<>();",
                 s!"for ({jet} {px} : {items}) " ++ "{"] ++ indent (cb.stmts ++ [s!"{keys}.add({cb.expr});"]) ++ ["}"],
               expr := s!"Ops.sortBy({items}, {keys})" })
  | .length xs => do
    let c ← compile ctx (← typed ctx xs) xs
    pure { c with expr := s!"Ops.size({c.expr})", prec := 15 }
  | .fold xs init acc x body => do
    let et ← match ← typed ctx xs with
      | .list et => pure et
      | other => throw s!"fold on {other.show}"
    let cxs ← compile ctx (.list et) xs
    let ci ← compile ctx t init
    let jt ← javaType t
    let jet ← javaType et
    withVar acc (fun pacc => withVar x (fun px => do
      let cb ← compile ((x, et) :: (acc, t) :: ctx) t body
      pure { stmts := cxs.stmts ++ ci.stmts ++ [s!"{jt} {pacc} = {ci.expr};", s!"for ({jet} {px} : {cxs.expr}) " ++ "{"]
               ++ indent (cb.stmts ++ [s!"{pacc} = {cb.expr};"]) ++ ["}"],
             expr := pacc }))
  | .listLit es =>
    match t with
    | .list et => do
      let cs ← compileAll ctx ((exprsList es).map (fun e => (et, e)))
      pure { stmts := cs.flatMap (·.stmts), expr := s!"List.<{← javaType et}>of({", ".intercalate (cs.map (·.expr))})" }
    | _ => throw s!"a list where {t.show} is expected"
  | .call op args => do
    let ts ← match typeArgs ctx op (some t) [] args with
      | .ok ts => pure ts
      | .error err => throw s!"the generator can't type the arguments of {op.name}: {err}"
    let cs ← compileAll ctx (ts.zip (exprsList args))
    match Op.java op ts with
    | some (.inline render) => pure { render cs with stmts := cs.flatMap (·.stmts) }
    | some (.classed of render) => do
      let cls ← javaType of
      pure { render cls cs with stmts := cs.flatMap (·.stmts) }
    | some (.runtime name) =>
      pure { stmts := cs.flatMap (·.stmts), expr := s!"Ops.{name}({", ".intercalate (cs.map (·.expr))})" }
    | none => throw s!"flow emit has no Java for the operation {op.name} on ({", ".intercalate (ts.map Ty.show)}) yet"
  | .provided name params res args => do
    -- A call is a statement of its own, where Lean makes it: Java can then neither skip it nor make it early.
    let cs ← compileAll ctx ((params.toList.map (·.2)).zip (exprsList args))
    let r ← freshName "answer"
    pure { stmts := cs.flatMap (·.stmts) ++ [s!"{← javaType res} {r} = provided.{providedFn name}({", ".intercalate (cs.map (·.expr))});"], expr := r }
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

/-- The scope a method starts with: the flow's names, and every Java name the class already has. -/
def Scope.start (f : Flow) (n : Node) (names : List (String × String)) : Scope :=
  { names, hint := classCase n.name ++ "Record",
    used := javaKeywords ++ classMembers ++ (flowNames f).node.map (·.2) ++ names.map (·.2) }

/-- The last parameter of a method whose code calls a provided interface. -/
def takesProvided (es : List Expr) : String := if callsAny es then ", Provided provided" else ""

/-- The last argument for such a method, from the method that runs the node. -/
def givesProvided (es : List Expr) : String := if callsAny es then ", state.provided" else ""

/-- A function node as a Java method. -/
def nodeFunction (f : Flow) (n : Node) : M (List String) := do
  let tr ← match n.kind, n.transform with
    | .function, some tr => pure tr
    | _, _ => throw s!"the node {n.name} isn't a function"
  let inT ← tyName (inputHint n) n.inTy
  let outT ← tyName (outputHint n) (.union n.outW)
  let (c, _) ← located s!"flow {f.name}, node {n.name}"
    ((compile (nodeCtx n) (.union n.outW) tr).run (Scope.start f n [("in", "input")]))
  pure ([s!"/** The node {docText n.name}. */",
    s!"public static {outT} {nodeFn f n}({inT} input{takesProvided [tr]}) " ++ "{"] ++ indent (c.stmts ++ [s!"return {c.expr};"]) ++ ["}"])

end Emit.Java
