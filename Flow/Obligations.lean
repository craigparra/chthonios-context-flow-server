import Flow.Exec
import Flow.Enumerate
import Flow.Json
import Flow.Goal
import Std.Data.HashSet
/-!
What the structure of a flow can't settle: that the guards on a case accept exactly one edge, that a gathering node
doesn't wait once every place is filled, and that a function node keeps its `ensures`. Each is an obligation. This
step searches for a counterexample among small values. It proves an obligation only when the search covered every
value there is. Step 4 of the design adds proofs.
-/
namespace Flow
open Lean (Json)

/-- How an obligation was proved. -/
inductive How where
  /-- The search tried every value there is. -/
  | tried
  /-- The tactic `flow_auto` proved it. -/
  | auto
  /-- A stored proof with this name proved it. -/
  | proof (name : String)
  deriving DecidableEq, Repr

inductive Status where
  | proved (how : How)
  | refuted (counterexample : Json)
  /-- Printed as `open`: nothing failed among the `searched` values, and that isn't all of them. -/
  | unsettled (searched : Nat) (cutShort : Bool)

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
    ⟨ins.filterMap (fun i => (eval World.none [("in", i)] tr).map (fun o => (i, o))), cutI, n.inTy.finite⟩
  | _, _ =>
    let (outs, cutO) := candidates (.union n.out) bound cap
    let perOut := max 1 (cap / max 1 outs.length)
    let fewer := ins.take perOut
    let (ps, cut) := capped cap (outs.flatMap (fun o => fewer.map (fun i => (i, o))))
    ⟨ps.filter (fun (i, o) => ensuresHolds World.none n i o), cut || cutI || cutO || fewer.length < ins.length,
      n.inTy.finite && (Ty.union n.out).finite⟩

def counterexample (n : Node) (i o : Value) : Json :=
  Json.mkObj [("in", i.toJson n.inTy), ("out", o.toJson (.union n.outW))]

/-- Tries the goal on each pair it is about. -/
def settle (n : Node) (ps : Pairs) (g : Goal) : Status :=
  -- The search can't evaluate a provided interface, so it tries nothing and proves nothing.
  if !g.calls.isEmpty then .unsettled 0 false else
  let tried := ps.pairs.filterMap (fun (i, o) => (g.fails World.none i o).map (fun bad => (i, o, bad)))
  match tried.find? (fun (_, _, bad) => bad) with
  | some (i, o, _) => .refuted (counterexample n i o)
  | none => if ps.all && !ps.cutShort then .proved .tried else .unsettled tried.length ps.cutShort

def join (sep : String) (parts : List String) : String := sep.intercalate parts

/-- What an obligation says, before anything has tried to settle it. -/
structure Claim where
  id : String
  /-- The node it is about. -/
  subject : String
  /-- `guards`, `gather` or `ensures`. -/
  kind : String
  /-- What must hold, in the flow language. -/
  statement : String
  /-- What a proof of it is a proof of. -/
  goal : Goal
  /-- The contracts a proof of it may assume: those of the provided interfaces it calls. -/
  assumes : List Contract := []
  /-- The same contracts as written: the interface and its contract's text. -/
  assumed : List (String × String) := []

structure Obligation extends Claim where
  status : Status
  /-- What a proof must prove, as Lean prints it. Empty until the prover has looked. -/
  lean : String := ""
  /-- Each stored proof that was tried and didn't prove it, with the reason. -/
  attempts : List (String × String) := []

/-- Every output of the case `tag` of the node `n` is accepted by exactly one edge. -/
def guardClaim (f : Flow) (n : Node) (tag : String) : Claim :=
  let shown := (edgesOn f n tag).map (fun e => if e.guard.isSome then s!"({e.guardText})" else s!"(true, on {e.name})")
  { id := s!"guards:{n.name}:{tag}", subject := n.name, kind := "guards",
    statement := s!"for every out of case {tag}: exactly one of {join ", " shown}",
    goal := guardGoal f n tag, assumes := contractsOf f.provided (guardGoal f n tag),
    assumed := assumedOf f.provided (guardGoal f n tag) }

/-- One for each case that doesn't end the run. A case with one edge and no guard needs none (`guardGoal_single`). -/
def guardClaims (f : Flow) (n : Node) : List Claim :=
  n.out.names.filterMap (fun tag =>
    if n.ends.contains tag || (edgesOn f n tag).map (·.guard) == [none] then none else some (guardClaim f n tag))

/-- A gathering node doesn't wait once every place is filled. -/
def gatherClaims (f : Flow) (n : Node) : List Claim :=
  match n.gathers, n.kind, n.transform with
  | some _, .function, some tr =>
    [{ id := s!"gather:{n.name}", subject := n.name, kind := "gather",
       statement := "for every in where no place of in.results is none: the output isn't Wait",
       goal := .gather n.inTy (.transform tr n.outW),
       assumes := contractsOf f.provided (.gather n.inTy (.transform tr n.outW)),
       assumed := assumedOf f.provided (.gather n.inTy (.transform tr n.outW)) }]
  | _, _, _ => []

/-- A function node's transform keeps its `ensures`. -/
def ensuresClaims (f : Flow) (n : Node) : List Claim :=
  match n.kind, n.transform, n.ensures with
  | .function, some tr, some ens =>
    [{ id := s!"ensures:{n.name}", subject := n.name, kind := "ensures",
       statement := s!"for every in, with out the transform's output: {n.ensuresText}",
       goal := .ensures n.inTy (.transform tr n.outW) ens,
       assumes := contractsOf f.provided (.ensures n.inTy (.transform tr n.outW) ens),
       assumed := assumedOf f.provided (.ensures n.inTy (.transform tr n.outW) ens) }]
  | _, _, _ => []

def nodeClaims (f : Flow) (n : Node) : List Claim :=
  guardClaims f n ++ gatherClaims f n ++ ensuresClaims f n

/-- Every obligation of a flow, unsettled. -/
def claims (f : Flow) : List Claim := f.nodes.flatMap (nodeClaims f)

/-- The guard of an edge, the goal that says it never holds, and what the search found: `refuted` when the guard
holds for some output, so the edge is live, and `proved` when it holds for none of every output there is. -/
structure Never where
  edge : String
  goal : Goal
  status : Status
  assumes : List Contract := []

/-- A node's obligations, and for each guarded edge that leaves it whether its guard can hold, both by the search. -/
def nodeResults (f : Flow) (n : Node) (bound cap : Nat) : List Obligation × List Never :=
  let cs := nodeClaims f n
  let guarded := (neverGoals f).filter (fun (e, _) => f.edges.any (fun x => x.name == e && x.src == n.name))
  if cs.isEmpty && guarded.isEmpty then ([], [])
  else
    let ps := pairsOf n bound cap
    (cs.map (fun c => { c with status := settle n ps c.goal }),
     guarded.map (fun (e, g) => { edge := e, goal := g, status := settle n ps g, assumes := contractsOf f.provided g }))

def obligations (f : Flow) (bound cap : Nat) : List Obligation :=
  f.nodes.flatMap (fun n => (nodeResults f n bound cap).1)

structure Check where
  flow : String
  /-- `unsound`, `open` or `sound`. -/
  status : String
  faults : List Fault
  obligations : List Obligation
  /-- Nodes that no path from the start reaches. -/
  unreached : List String
  /-- Each guarded edge, and whether its guard can hold. -/
  nevers : List Never := []
  /-- Stored proofs that weren't used, each with the reason. -/
  strays : List (String × String) := []
  /-- Each contract the flow's calls rest on, as the interface and the contract's text. Nothing here checks one. -/
  assumed : List (String × String) := []
  /-- What couldn't be checked, and why: a node's examples against an `ensures` that calls a provided interface. -/
  unchecked : List String := []

def Status.isRefuted : Status → Bool
  | .refuted _ => true
  | _ => false

def Status.isOpen : Status → Bool
  | .unsettled _ _ => true
  | _ => false

def Status.isProved : Status → Bool
  | .proved _ => true
  | _ => false

/-- `unsound`, `open` or `sound`, from the faults and the obligations. -/
def statusOf (faults : List Fault) (obs : List Obligation) : String :=
  if !faults.isEmpty || obs.any (·.status.isRefuted) then "unsound"
  else if obs.any (·.status.isOpen) then "open" else "sound"

/-- The edges that are never taken: their guard is proved never to hold. -/
def Check.deadEdges (c : Check) : List String := (c.nevers.filter (·.status.isProved)).map (·.edge)

/-- The provided interfaces the flow's expressions call. -/
def Flow.calls (f : Flow) : List String :=
  let of := fun (e : Option Expr) => match e with | some e => e.calls | none => []
  f.nodes.flatMap (fun n => of n.transform ++ of n.ensures)
    ++ f.edges.flatMap (fun e => of e.guard ++ e.bind.calls ++ of e.each)

/-- Checks one flow. The obligations are looked at only when the structure has no faults, because they are stated
over a flow whose types agree. -/
def checkFlow (flows : List Flow) (f : Flow) (bound cap : Nat) : Check :=
  let faults := faultsOf flows f
  let results := if faults.isEmpty then f.nodes.map (fun n => nodeResults f n bound cap) else []
  let obs := results.flatMap (·.1)
  { flow := f.name, status := statusOf faults obs, faults, obligations := obs, unreached := unreached f,
    nevers := results.flatMap (·.2),
    assumed := f.provided.filterMap (fun d =>
      if f.calls.contains d.name && d.ensures.isSome then some (d.name, d.ensuresText) else none),
    unchecked := f.nodes.filterMap (fun n =>
      if n.ensuresCalls && !n.examples.isEmpty then
        some s!"{n.name}: its examples aren't held to its ensures, which calls a provided interface"
      else none) }

end Flow
