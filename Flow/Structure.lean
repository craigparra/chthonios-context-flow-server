import Flow.Graph
import Flow.Eval
import Flow.Typing
/-!
The structural checker.

`nodeOk`, `edgeOk` and `flowOk` are the conditions the theorems rest on. `faultsOf` says in words what is wrong, and
is empty only when those conditions hold.

Two of the conditions are certificates. The checker works out a rank for each node, and for each flow, and then
checks edge by edge that every step goes down in rank unless it spends a bound. The theorems use only that check.
-/
namespace Flow

structure Fault where
  /-- The flow, node or edge at fault. -/
  subject : String
  message : String
  deriving Repr, BEq

def isOk : Except ε α → Bool
  | .ok _ => true
  | .error _ => false

def Fields.toList' : Fields → List (String × Ty) := Fields.toList

/-- What a name is bound to inside a node: its input. -/
def nodeCtx (n : Node) : Ctx := [("in", n.inTy)]

/-- What a name is bound to on an edge: `out`, the payload of the edge's case, and `in`, the source node's input. -/
def edgeCtx (n : Node) (ct : Ty) : Ctx := [("out", ct), ("in", n.inTy)]

/-- The input of a gathering node: what the split node gave, and one place for each run. -/
def gatherIn (ct : Ty) (results : Fields) : Ty :=
  Ty.recordOf [("from", ct), ("results", .list (Ty.opt (.union results)))]

/-- The cases a run of the flow can end at, each with what it carries. The first node to name a case decides its type. -/
def results (f : Flow) : Fields :=
  let add (acc : Fields) (n : Node) : Fields :=
    n.ends.foldl (fun acc tag =>
      match acc.find? tag, n.out.find? tag with
      | none, some t => acc.snoc tag t
      | _, _ => acc) acc
  f.nodes.foldl add .nil

def iterate (step : α → α) : Nat → α → α
  | 0, a => a
  | k + 1, a => iterate step k (step a)

/-- Adds what `next` leads to from `frontier`, one round at a time, and stops when a round adds nothing. -/
def reach (next : String → List String) : Nat → List String → List String → List String
  | 0, _, seen => seen
  | k + 1, frontier, seen =>
    let fresh := (frontier.flatMap next).foldl
      (fun acc t => if seen.contains t || acc.contains t then acc else acc ++ [t]) []
    if fresh.isEmpty then seen else reach next k fresh (seen ++ fresh)

/-- Everything `next` leads to from `start`, in `rounds` rounds. -/
def closure (next : String → List String) (rounds : Nat) (start : List String) : List String :=
  reach next rounds start start

/-- Where a step from `name` leads without spending a bound: an unbounded edge's `to`, a bounded edge's `otherwise`. -/
def downTargets (f : Flow) (name : String) : List String :=
  f.edges.filterMap (fun e =>
    if e.src == name then (if e.bound.isNone then some e.dst else e.otherwise) else none)

/-- The down targets that don't lead back to `name`. A step that leads back is on a cycle, which is a fault. -/
def soundTargets (f : Flow) (name : String) : List String :=
  (downTargets f name).filter (fun t => !(closure (downTargets f) f.nodes.length [t]).contains name)

def rankStep (targets : List (String × List String)) (r : List (String × Nat)) : List (String × Nat) :=
  targets.map (fun (name, ts) => (name, (ts.map (fun t => (r.lookup t).getD 0 + 1)).foldl max 0))

/-- A rank for each node: one more than the highest rank it can step down to. -/
def ranks (f : Flow) : List (String × Nat) :=
  let targets := f.nodes.map (fun n => (n.name, soundTargets f n.name))
  iterate (rankStep targets) f.nodes.length (f.nodes.map (fun n => (n.name, 0)))

def rankIn (r : List (String × Nat)) (name : String) : Nat := (r.lookup name).getD 0

def rankOf (f : Flow) (name : String) : Nat := rankIn (ranks f) name

def maxRank (f : Flow) : Nat := ((ranks f).map (·.2)).foldl max 0

/-- The flows a flow runs: those its `flow` nodes stand for, and those its `each` edges run. -/
def refs (f : Flow) : List String := f.nodes.filterMap (·.sub) ++ f.edges.filterMap (·.via)

def flowRefs (flows : List Flow) (name : String) : List String :=
  match findFlow flows name with
  | some f => refs f
  | none => []

/-- The flow and every flow it runs, in the file's order. -/
def flowsFor (flows : List Flow) (f : Flow) : List Flow :=
  let names := closure (flowRefs flows) flows.length [f.name]
  flows.filter (fun g => names.contains g.name)

def flowRankStep (flows : List Flow) (r : List (String × Nat)) : List (String × Nat) :=
  flows.map (fun f => (f.name,
    (((refs f).filter (fun t => !(closure (flowRefs flows) flows.length [t]).contains f.name)).map
      (fun t => (r.lookup t).getD 0 + 1)).foldl max 0))

def flowRanks (flows : List Flow) : List (String × Nat) :=
  iterate (flowRankStep flows) flows.length (flows.map (fun f => (f.name, 0)))

def flowRankOf (flows : List Flow) (name : String) : Nat := ((flowRanks flows).lookup name).getD 0

def guardOk (ctx : Ctx) : Option Expr → Bool
  | none => true
  | some g => isOk (typeOf ctx (some .bool) g)

/-- The start node exists. -/
def flowOk (f : Flow) : Bool := (f.node? f.start).isSome

/-- The conditions on a node that the theorems rest on. -/
def nodeOk (flows : List Flow) (f : Flow) (n : Node) : Bool :=
  n.out.find? "Wait" == none
  && n.ends.all (fun tag => (n.out.find? tag).isSome && n.out.find? tag == (results f).find? tag)
  && n.out.names.all (fun tag => n.ends.contains tag || f.edges.any (fun e => e.src == n.name && e.onCase == tag))
  && match n.kind with
     | .function =>
       match n.transform with
       | some tr => isOk (typeOf (nodeCtx n) (some (.union n.outW)) tr)
       | none => false
     | .flow =>
       match n.sub with
       | some gname =>
         match findFlow flows gname with
         | some g =>
           match g.node? g.start with
           | some s =>
             s.inTy == n.inTy && flowRankOf flows g.name < flowRankOf flows f.name
               && (results g).toList.all (fun p => n.out.find? p.1 == some p.2)
           | none => false
         | none => false
       | none => false
     | _ => true

/-- The conditions on an edge that the theorems rest on, given the flow's ranks. -/
def edgeOkWith (r : List (String × Nat)) (flows : List Flow) (f : Flow) (e : Edge) : Bool :=
  match f.node? e.src with
  | none => false
  | some n =>
    match n.out.find? e.onCase with
    | none => false
    | some ct =>
      guardOk (edgeCtx n ct) e.guard &&
      match f.node? e.dst with
      | none => false
      | some d =>
        match e.each with
        | none =>
          isOk (typeOf (edgeCtx n ct) (some d.inTy) e.bind) &&
          match e.bound, e.otherwise with
          | none, none => rankIn r e.dst < rankIn r e.src
          | some _, some o =>
            match f.node? o with
            | some on => on.inTy == d.inTy && rankIn r o < rankIn r e.src
            | none => false
          | _, _ => false
        | some ex =>
          match typeOf (edgeCtx n ct) none ex, e.via with
          | .ok (.list et), some gname =>
            match findFlow flows gname with
            | some g =>
              match g.node? g.start with
              | some s =>
                e.bound.isNone && flowRankOf flows g.name < flowRankOf flows f.name
                  && isOk (typeOf (("it", et) :: edgeCtx n ct) (some s.inTy) e.bind)
                  && d.inTy == gatherIn ct (results g)
                  && rankIn r e.dst < rankIn r e.src
              | none => false
            | none => false
          | _, _ => false

/-- The conditions on an edge that the theorems rest on. -/
def edgeOk (flows : List Flow) (f : Flow) (e : Edge) : Bool := edgeOkWith (ranks f) flows f e

/-- Whether an output keeps the node's `ensures`, for an input. A node without one promises nothing. -/
def ensuresHolds (wd : World) (n : Node) (i o : Value) : Bool :=
  match n.ensures with
  | none => true
  | some ens => eval wd [("out", o), ("in", i)] ens == some (.bool true)

/-- Whether the node's `ensures` calls a provided interface. -/
def Node.ensuresCalls (n : Node) : Bool :=
  match n.ensures with
  | some e => !e.calls.isEmpty
  | none => false

def need (ok : Bool) (subject message : String) : List Fault :=
  if ok then [] else [⟨subject, message⟩]

def whyNot (r : Except String α) : String :=
  match r with
  | .ok _ => ""
  | .error e => e

def repeats (names : List String) : List String :=
  let rec go (seen out : List String) : List String → List String
    | [] => out
    | n :: rest =>
      if seen.contains n then go seen (if out.contains n then out else out ++ [n]) rest
      else go (n :: seen) out rest
  go [] [] names

def flowDetail (flows : List Flow) (f : Flow) : List Fault :=
  need ((flows.filter (·.name == f.name)).length ≤ 1) f.name s!"the flow {f.name} is defined twice"
  ++ (repeats (f.nodes.map (·.name))).map (fun n => ⟨n, s!"the node {n} is defined twice"⟩)
  ++ (repeats (f.edges.map (·.name))).map (fun n => ⟨n, s!"the edge {n} is defined twice"⟩)
  ++ need (flowOk f) f.name s!"the start node {f.start} doesn't exist"

def kindName : NodeKind → String
  | .function => "function" | .relation => "relation" | .effect => "effect" | .handoff => "handoff" | .flow => "flow"

def nodeDetail (flows : List Flow) (f : Flow) (n : Node) : List Fault :=
  let s := n.name
  let leaving := f.edges.filter (·.src == n.name)
  let fields : List Fault :=
    match n.kind with
    | .handoff =>
      need (n.out == .nil && n.ends.isEmpty && n.transform.isNone && n.ensures.isNone && n.gathers.isNone
          && n.sub.isNone && leaving.isEmpty) s
        "a handoff takes only in: it has no out, no ends, no transform, and no edge leaves it"
    | .function =>
      need n.transform.isSome s "a function node needs a transform"
      ++ need n.sub.isNone s "only a flow node takes the field flow"
    | .relation =>
      need n.ensures.isSome s "a relation node needs ensures"
      ++ need n.transform.isNone s "only a function node takes a transform"
      ++ need n.sub.isNone s "only a flow node takes the field flow"
      ++ need n.gathers.isNone s "only a function node gathers"
    | .effect =>
      need n.transform.isNone s "only a function node takes a transform"
      ++ need n.sub.isNone s "only a flow node takes the field flow"
      ++ need n.gathers.isNone s "only a function node gathers"
    | .flow =>
      need n.transform.isNone s "only a function node takes a transform"
      ++ need n.gathers.isNone s "only a function node gathers"
      ++ (match n.sub with
          | none => need false s "a flow node needs the field flow, naming the flow it stands for"
          | some gname =>
            match findFlow flows gname with
            | none => need false s s!"no flow is called {gname}"
            | some g =>
              match g.node? g.start with
              | none => []
              | some st =>
                need (st.inTy == n.inTy) s
                  s!"its in must be the in of {gname}'s start node, {st.inTy.show}"
                ++ need (flowRankOf flows g.name < flowRankOf flows f.name) s
                  s!"the flows {f.name} and {gname} run each other in a cycle"
                ++ ((results g).toList.filter (fun p => n.out.find? p.1 != some p.2)).map (fun p =>
                  ⟨s, s!"its out lacks the case {p.1} {p.2.show}, which ends {gname}"⟩))
  let types : List Fault :=
    (match n.transform, n.kind with
     | some tr, .function =>
       let r := typeOf (nodeCtx n) (some (.union n.outW)) tr
       need (isOk r) s s!"the transform isn't of the out type: {whyNot r}"
     | _, _ => [])
    ++ (match n.ensures with
        | some en =>
          let r := typeOf (("out", .union n.outW) :: nodeCtx n) (some .bool) en
          need (isOk r) s s!"ensures must be a Bool over in and out: {whyNot r}"
        | none => [])
    ++ n.badExamples.map (fun e => ⟨s, s!"an example isn't of the node's types: {e}"⟩)
    ++ need (n.out.find? "Wait" == none) s "no case may be called Wait: a gathering node gets it without declaring it"
    ++ (n.ends.filter (fun tag => (n.out.find? tag).isNone)).map (fun tag => ⟨s, s!"ends names {tag}, which isn't a case"⟩)
    ++ (n.ends.filter (fun tag => (n.out.find? tag).isSome && n.out.find? tag != (results f).find? tag)).map (fun tag =>
      ⟨s, s!"the case {tag} ends the flow here with one type and at another node with another"⟩)
  let gathering : List Fault :=
    match n.gathers with
    | none => []
    | some en =>
      need (f.edges.any (fun e => e.name == en && e.each.isSome && e.dst == n.name)) s
        s!"it gathers {en}, which isn't an each edge that comes to it"
  let cases : List Fault :=
    n.out.names.flatMap (fun tag =>
      let es := leaving.filter (·.onCase == tag)
      if n.ends.contains tag then
        need es.isEmpty s s!"the case {tag} ends the run, so no edge may leave on it"
      else
        need (!es.isEmpty) s s!"the case {tag} has no edge and isn't in ends"
        ++ need (es.length ≤ 1 || es.all (·.guard.isSome)) s
          s!"the case {tag} has several edges, so each needs a guard")
  fields ++ types ++ gathering ++ cases

def edgeDetail (rk : List (String × Nat)) (flows : List Flow) (f : Flow) (e : Edge) : List Fault :=
  let s := e.name
  match f.node? e.src with
  | none => need false s s!"from names {e.src}, which isn't a node"
  | some n =>
    match n.out.find? e.onCase with
    | none => need false s s!"{e.src} has no case {e.onCase}"
    | some ct =>
      let ctx := edgeCtx n ct
      let guard : List Fault :=
        match e.guard with
        | some g =>
          let r := typeOf ctx (some .bool) g
          need (isOk r) s s!"the guard must be a Bool: {whyNot r}"
        | none => []
      let pairing : List Fault :=
        match e.bound, e.otherwise with
        | some _, none => need false s "a bound needs an otherwise: where the run goes when the bound is spent"
        | none, some _ => need false s "otherwise needs a bound"
        | _, _ => []
      match f.node? e.dst with
      | none => guard ++ pairing ++ need false s s!"to names {e.dst}, which isn't a node"
      | some d =>
        guard ++ pairing ++
        match e.each with
        | none =>
          let r := typeOf ctx (some d.inTy) e.bind
          need e.via.isNone s "only an each edge takes via"
          ++ need d.gathers.isNone s s!"{e.dst} is a gathering node, and only its each edge may come to it"
          ++ need (isOk r) s s!"bind must give the in of {e.dst}: {whyNot r}"
          ++ (match e.bound, e.otherwise with
              | none, none =>
                need (rankIn rk e.dst < rankIn rk e.src) s "it is part of a cycle with no bound"
              | some _, some o =>
                match f.node? o with
                | none => need false s s!"otherwise names {o}, which isn't a node"
                | some on =>
                  need (on.inTy == d.inTy) s
                    s!"the otherwise node {o} must take what {e.dst} takes, {d.inTy.show}"
                  ++ need (rankIn rk o < rankIn rk e.src) s "its otherwise is part of a cycle with no bound"
              | _, _ => [])
        | some ex =>
          need (e.bound.isNone && e.otherwise.isNone) s "an each edge takes no bound"
          ++ need (d.gathers == some e.name) s s!"{e.dst} must be the gathering node of this edge: give it gathers: {e.name}"
          ++ (match typeOf ctx none ex with
              | .ok (.list et) =>
                match e.via with
                | none => need false s "an each edge needs via: the flow to run for each element"
                | some gname =>
                  match findFlow flows gname with
                  | none => need false s s!"via names {gname}, which isn't a flow"
                  | some g =>
                    match g.node? g.start with
                    | none => []
                    | some st =>
                      let r := typeOf (("it", et) :: ctx) (some st.inTy) e.bind
                      need (flowRankOf flows g.name < flowRankOf flows f.name) s
                        s!"the flows {f.name} and {gname} run each other in a cycle"
                      ++ need (isOk r) s s!"bind must give the in of {gname}'s start node: {whyNot r}"
                      ++ need (d.inTy == gatherIn ct (results g)) s
                        s!"the in of the gathering node {e.dst} must be {(gatherIn ct (results g)).show}"
                      ++ need (rankIn rk e.dst < rankIn rk e.src) s "it is part of a cycle with no bound"
              | .ok t => need false s s!"each must give a list, found {t.show}"
              | .error err => need false s s!"each must give a list: {err}")

/-- The faults of a flow's own: its name, its nodes' and edges' names, its start. -/
def flowFaults (flows : List Flow) (f : Flow) : List Fault :=
  let detail := flowDetail flows f
  if detail.isEmpty && !flowOk f then [⟨f.name, "this flow doesn't pass the checker"⟩] else detail

/-- A promise must be one that something checks. A flow node's output is what its flow ends with, so it has no
`ensures` of its own. An example is an answer the node gave, so it keeps the node's `ensures`. -/
def promiseFaults (n : Node) : List Fault :=
  -- An `ensures` that calls a provided interface can't be evaluated here, so an example isn't held to it.
  need (n.kind != .flow || n.ensures.isNone) n.name
    "a flow node takes no ensures: what it gives is what its flow ends with, so write ensures on that flow's nodes"
  ++ (if n.ensuresCalls then [] else n.examples.zipIdx.flatMap (fun (ex, i) =>
      need (ensuresHolds World.none n ex.1 ex.2) n.name s!"example {i} breaks the node's ensures"))

def nodeFaults (flows : List Flow) (f : Flow) (n : Node) : List Fault :=
  let detail := nodeDetail flows f n ++ promiseFaults n
  if detail.isEmpty && !nodeOk flows f n then [⟨n.name, "this node doesn't pass the checker"⟩] else detail

def edgeFaultsWith (r : List (String × Nat)) (flows : List Flow) (f : Flow) (e : Edge) : List Fault :=
  let detail := edgeDetail r flows f e
  if detail.isEmpty && !edgeOkWith r flows f e then [⟨e.name, "this edge doesn't pass the checker"⟩] else detail

/-- Everything wrong with the structure of `f`. Empty means it passes. The ranks are worked out once. -/
def faultsOf (flows : List Flow) (f : Flow) : List Fault :=
  let r := ranks f
  flowFaults flows f ++ f.nodes.flatMap (nodeFaults flows f) ++ f.edges.flatMap (edgeFaultsWith r flows f)

/-- The nodes that no path from the start reaches. -/
def unreached (f : Flow) : List String :=
  let step (seen : List String) : List String :=
    f.edges.foldl (fun seen e =>
      if seen.contains e.src then
        let seen := if seen.contains e.dst then seen else seen ++ [e.dst]
        match e.otherwise with
        | some o => if seen.contains o then seen else seen ++ [o]
        | none => seen
      else seen) seen
  let seen := iterate step (f.nodes.length + 1) [f.start]
  (f.nodes.map (·.name)).filter (fun n => !seen.contains n)

end Flow
