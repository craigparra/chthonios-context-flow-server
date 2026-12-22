import Flow.Exec
import Flow.Enumerate
import Flow.Json
import Std.Data.HashSet
/-!
What the structure of a flow can't settle: that the guards on a case accept exactly one edge, that a gathering node
doesn't wait once every place is filled, and that a function node keeps its `ensures`. Each is an obligation. This
step searches for a counterexample among small values. It proves an obligation only when the search covered every
value there is. Step 4 of the design adds proofs.
-/
namespace Flow
open Lean (Json)

inductive Status where
  | proved
  | refuted (counterexample : Json)
  /-- Printed as `open`: nothing failed among the `searched` values, and that isn't all of them. -/
  | unsettled (searched : Nat) (cutShort : Bool)

structure Obligation where
  id : String
  /-- The node it is about. -/
  subject : String
  /-- `guards`, `gather` or `ensures`. -/
  kind : String
  /-- What must hold, in the flow language. -/
  statement : String
  status : Status

mutual
/-- A type with finitely many values, all of which `enumerate` gives. -/
def Ty.finite : Ty → Bool
  | .bool => true
  | .record fs => fs.allFinite
  | .union cs => cs.allFinite
  | _ => false
def Fields.allFinite : Fields → Bool
  | .nil => true
  | .cons _ t rest => t.finite && rest.allFinite
end

/-- Drops a value that came earlier. Two values of one type are the same when their JSON is. -/
def distinct (t : Ty) (vs : List Value) : List Value :=
  (vs.foldl (fun (acc : List Value × Std.HashSet String) v =>
    let key := (v.toJson t).compress
    if acc.2.contains key then acc else (v :: acc.1, acc.2.insert key)) ([], {})).1.reverse

/-- Values of `t` to try, smallest first: all of them for a finite type, and otherwise those of each size up to
`bound`. The `Bool` says some were left out for the cap. -/
def candidates (t : Ty) (bound cap : Nat) : List Value × Bool :=
  if t.finite then enumerate t bound cap
  else
    let parts := (List.range (bound + 1)).map (fun size => enumerate t size cap)
    let (vs, cut) := capped cap (distinct t (parts.flatMap (·.1)))
    (vs, cut || parts.any (·.2))

structure Pairs where
  /-- An input, and an output the node may give for it. -/
  pairs : List (Value × Value)
  cutShort : Bool
  /-- The pairs are every pair there is, unless `cutShort`. -/
  all : Bool

/-- What to try a node with. A function node's outputs are its transform's. Any other node may give any output of
its type that meets its `ensures`. A flow node has no `ensures`, so every output of its type is tried. -/
def pairsOf (n : Node) (bound cap : Nat) : Pairs :=
  let (ins, cutI) := candidates n.inTy bound cap
  match n.kind, n.transform with
  | .function, some tr =>
    ⟨ins.filterMap (fun i => (eval [("in", i)] tr).map (fun o => (i, o))), cutI, n.inTy.finite⟩
  | _, _ =>
    let (outs, cutO) := candidates (.union n.out) bound cap
    let perOut := max 1 (cap / max 1 outs.length)
    let fewer := ins.take perOut
    let (ps, cut) := capped cap (outs.flatMap (fun o => fewer.map (fun i => (i, o))))
    ⟨ps.filter (fun (i, o) => ensuresHolds n i o), cut || cutI || cutO || fewer.length < ins.length,
      n.inTy.finite && (Ty.union n.out).finite⟩

def counterexample (n : Node) (i o : Value) : Json :=
  Json.mkObj [("in", i.toJson n.inTy), ("out", o.toJson (.union n.outW))]

/-- Tries `fails` on each pair it applies to. `fails` gives `none` for a pair the obligation isn't about. -/
def settle (n : Node) (ps : Pairs) (fails : Value → Value → Option Bool) : Status :=
  let tried := ps.pairs.filterMap (fun (i, o) => (fails i o).map (fun bad => (i, o, bad)))
  match tried.find? (fun (_, _, bad) => bad) with
  | some (i, o, _) => .refuted (counterexample n i o)
  | none => if ps.all && !ps.cutShort then .proved else .unsettled tried.length ps.cutShort

def join (sep : String) (parts : List String) : String := sep.intercalate parts

/-- For each case with a guarded edge: every output of that case is accepted by exactly one edge. -/
def guardObligations (f : Flow) (n : Node) (ps : Pairs) : List Obligation :=
  n.out.names.filterMap (fun tag =>
    let es := f.edges.filter (fun e => e.src == n.name && e.onCase == tag)
    if es.all (fun e => e.guard.isNone) then none
    else
      let shown := es.map (fun e => if e.guard.isSome then s!"({e.guardText})" else s!"(true, on {e.name})")
      some {
        id := s!"guards:{n.name}:{tag}", subject := n.name, kind := "guards",
        statement := s!"for every out of case {tag}: exactly one of {join ", " shown}",
        status := settle n ps (fun i o =>
          match o with
          | .tag t p =>
            if t == tag then
              some ((es.filter (fun e => guardHolds [("out", p), ("in", i)] e == some true)).length != 1)
            else none
          | _ => none) })

def filled (i : Value) : Bool :=
  match i with
  | .record fs =>
    match fs.find? "results" with
    | some (.list places) => places.toList.all (fun p => p != Value.none)
    | _ => false
  | _ => false

/-- A gathering node doesn't wait once every place is filled. -/
def gatherObligations (n : Node) (ps : Pairs) : List Obligation :=
  if n.gathers.isNone then []
  else [{
    id := s!"gather:{n.name}", subject := n.name, kind := "gather",
    statement := "for every in where no place of in.results is none: the output isn't Wait",
    status := settle n ps (fun i o =>
      if filled i then
        match o with
        | .tag t _ => some (t == "Wait")
        | _ => some true
      else none) }]

/-- A function node's transform keeps its `ensures`. -/
def ensuresObligations (n : Node) (ps : Pairs) : List Obligation :=
  if n.kind != .function || n.ensures.isNone then []
  else [{
    id := s!"ensures:{n.name}", subject := n.name, kind := "ensures",
    statement := s!"for every in, with out the transform's output: {n.ensuresText}",
    status := settle n ps (fun i o => some (!ensuresHolds n i o)) }]

def obligations (f : Flow) (bound cap : Nat) : List Obligation :=
  f.nodes.flatMap (fun n =>
    if n.kind == .handoff then []
    else
      let ps := pairsOf n bound cap
      guardObligations f n ps ++ gatherObligations n ps ++ ensuresObligations n ps)

structure Check where
  flow : String
  /-- `unsound`, `open` or `sound`. -/
  status : String
  faults : List Fault
  obligations : List Obligation
  unreached : List String

/-- Checks one flow. The obligations are looked at only when the structure has no faults, because they are stated
over a flow whose types agree. -/
def checkFlow (flows : List Flow) (f : Flow) (bound cap : Nat) : Check :=
  let faults := faultsOf flows f
  let obs := if faults.isEmpty then obligations f bound cap else []
  let refuted := obs.any (fun o => match o.status with
    | .refuted _ => true
    | _ => false)
  let unsettled := obs.any (fun o => match o.status with
    | .unsettled _ _ => true
    | _ => false)
  { flow := f.name,
    status := if !faults.isEmpty || refuted then "unsound" else if unsettled then "open" else "sound",
    faults, obligations := obs, unreached := unreached f }

end Flow
