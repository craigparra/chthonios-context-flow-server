import Flow.Command
import Emit.Boundary
import Emit.Words
import Emit.Sha256
/-!
Answers for what a flow doesn't compute: what an effect or relation node gives.

A fixture is computed by Lean, so Lean needs an answer wherever a run asks for one. A **policy** gives them, in a
fixed way: a node's own example for that input, else an output at the edges of its type that keeps its `ensures`.
One policy prefers each case of each such node, so that every edge after one is reached by some run. Any answer
that keeps `ensures` is one the flow's proofs cover.
-/
namespace Emit
open Flow
open Lean (Json)

/-- Whether an output keeps the node's `ensures` for an input, and the one edge it takes. -/
def judged (wd : World) (f : Flow) (n : Node) (input out : Value) : Bool × Option String :=
  let edge := match out with
    | .tag tag payload =>
      if (n.gathers.isSome && tag == "Wait") || n.ends.contains tag then none
      else
        match pick wd [("out", payload), ("in", input)] (f.edges.filter (fun e => e.src == n.name && e.onCase == tag)) with
        | .one e => some e.name
        | _ => none
    | _ => none
  (ensuresHolds wd n input out, edge)

/-- The outputs at the edges of the node's type that keep its `ensures` for an input. -/
def keeping (wd : World) (n : Node) (input : Value) : List Value :=
  (boundary [] (.union n.outW)).filter (ensuresHolds wd n input)

/-- The node's example for an input, when it keeps `ensures`. -/
def exampleFor (wd : World) (n : Node) (input : Value) : Option Value :=
  (n.examples.find? (fun ex => ex.1 == input && ensuresHolds wd n ex.1 ex.2)).map (·.2)

def caseOf : Value → String
  | .tag t _ => t
  | _ => ""

structure Policy where
  name : String
  answers : Answers
  /-- The flow, node and case it prefers. -/
  wants : Option (String × String × String) := none

/-- The effect and relation nodes of `f` and of every flow it runs. -/
def suppliedNodes (flows : List Flow) (f : Flow) : List (Flow × Node) :=
  let names := closure (flowRefs flows) flows.length [f.name]
  (flows.filter (fun g => names.contains g.name)).flatMap (fun g => (g.nodes.filter isSupplied).map (fun n => (g, n)))

/-- `examples` answers as `flow run` does with no answers given: a node's example, or nothing. Then a policy for
each case of each node, which prefers that case and answers every node, and one for each node, in which that node
alone gives no answer. `wants` names the case, or is empty for no answer. -/
def policies (wd : World) (flows : List Flow) (f : Flow) : List Policy :=
  let nodeOf := fun (flow node : String) => (findFlow flows flow).bind (·.node? node)
  let first : Policy := { name := "examples", answers := fun flow node input => (nodeOf flow node).bind (exampleFor wd · input) }
  let prefer := (suppliedNodes flows f).flatMap (fun (g, n) => n.out.names.map (fun c => (g, n, c)))
  let names := distinct (prefer.map (fun (_, n, c) => s!"prefer-{n.name}-{c}")) ["examples"]
  let general := fun (flow node : String) (input : Value) =>
    (nodeOf flow node).bind (fun m => (exampleFor wd m input).orElse (fun _ => (keeping wd m input).head?))
  let quiet := suppliedNodes flows f
  let silent := (distinct (quiet.map (fun (_, n) => s!"silent-{n.name}")) ("examples" :: names)).zip quiet |>.map
    (fun (name, g, n) =>
      { name, wants := some (g.name, n.name, ""),
        answers := fun flow node input => if flow == g.name && node == n.name then none else general flow node input })
  first :: ((names.zip prefer).map (fun (name, g, n, c) =>
    { name, wants := some (g.name, n.name, c),
      answers := fun flow node input =>
        (nodeOf flow node).bind (fun m =>
          let ex := exampleFor wd m input
          let ks := keeping wd m input
          if flow == g.name && node == n.name then
            (ex.filter (caseOf · == c)).orElse (fun _ => (ks.find? (caseOf · == c)).orElse (fun _ => ex.orElse (fun _ => ks.head?)))
          else ex.orElse (fun _ => ks.head?)) }) ++ silent)

/-- An answer for every effect and relation node: its example for the input, else the first output at the edges of
its type that keeps its `ensures`. -/
def generalAnswers (wd : World) (flows : List Flow) : Answers := fun flow node input =>
  ((findFlow flows flow).bind (·.node? node)).bind (fun m => (exampleFor wd m input).orElse (fun _ => (keeping wd m input).head?))

/-- The answers a run used: each flow's name, to each node's name, to its pairs of `in` and `out`. They are kept by
flow because two flows may each have a node of one name. `flow run --answers` reads the inner objects. -/
def answersUsed (flows : List Flow) (visits : List Visit) : Json :=
  let pairs := visits.filterMap (fun v =>
    match (findFlow flows v.flow).bind (·.node? v.node), v.output with
    | some n, some o =>
      if isSupplied n then some ((v.flow, n.name), Json.mkObj [("in", v.input.toJson n.inTy), ("out", o.toJson (.union n.outW))]) else none
    | _, _ => none)
  let keys := (pairs.map (·.1)).eraseDups
  let flowNames := (keys.map (·.1)).eraseDups
  Json.mkObj (flowNames.map (fun flow => (flow, Json.mkObj ((keys.filter (·.1 == flow)).map (fun key =>
    (key.2, Json.arr ((pairs.filter (·.1 == key)).map (·.2)).eraseDups.toArray))))))

/-! Lean doesn't know what a provided interface answers. Any answer of the interface's type that keeps its contract
is a world the proofs cover, so a fixture makes its answers up, and carries them. -/

/-- What a world answers: each row is an interface's name and signature, the arguments, and the answer. -/
abbrev Table := List (String × Fields × Ty × List Value × Value)

/-- A call the world has no answer for: the interface's name and signature, and the arguments. -/
abbrev Lack := String × Fields × Ty × List Value

/-- The call with its result type, which the first flow that declares the interface so gives. -/
def lackOf (flows : List Flow) (found : String × Fields × List Value) : Option Lack :=
  let (name, params, arguments) := found
  (flows.findSome? (fun f => f.provided.find? (fun d => d.name == name && d.params == params))).map
    (fun d => (name, params, d.res, arguments))

def hexBytes (hex : String) : List Nat :=
  let digit := fun (c : Char) => if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec pairs : List Char → List Nat
    | a :: b :: rest => (digit a * 16 + digit b) :: pairs rest
    | _ => []
  pairs hex.toList

/-- The answer a fixture makes up for a call: a value at the edges of the result's type that keeps the interface's
contract. The values are taken in turn, by how many answers the world already has, so that a guard which calls one
goes both ways and two interfaces of one type seldom answer alike. `hash.sha256` is the one interface Lean can compute, so its answer is the digest. `none` when no
such value keeps the contract. -/
def madeUp (flows : List Flow) (lack : Lack) (had : Nat := 0) : Option Value :=
  let (name, params, res, arguments) := lack
  let decl := flows.findSome? (fun f => f.provided.find? (fun d => d.name == name && d.params == params && d.res == res))
  let keeps := fun (o : Value) =>
    match decl.bind (·.contract?) with
    | some c => givesTrue World.none (("out", o) :: bindParams c.params arguments) c.ens
    | none => true
  let known := match name, arguments with
    | "hash.sha256", [.bytes bs] => [Value.bytes (hexBytes (sha256 (ByteArray.mk (bs.map Nat.toUInt8).toArray)))]
    | _, _ => []
  let keeping := if known.isEmpty then (boundary [] res).filter keeps else known.filter keeps
  keeping[had % keeping.length]?

/-- Runs in the world a table makes, and while the run says a call lacks an answer, makes one up and runs again,
for at most 64 answers. A call nothing can answer is left: the run then rests for want of it, as the package does.
`turn` moves which value an answer starts from, for a search that wants another world. -/
def answered (flows : List Flow) (table : Table) (run : World → α × Option Lack) (turn : Nat := 0) : α × Table :=
  loop 64 table
where
  loop : Nat → Table → α × Table
    | 0, t => ((run (World.ofTable t)).1, t)
    | k + 1, t =>
      match run (World.ofTable t) with
      | (a, none) => (a, t)
      | (a, some (name, params, res, arguments)) =>
        if t.any (fun (n, ps, r, given, _) => n == name && ps == params && r == res && given == arguments) then (a, t)
        else
          match madeUp flows (name, params, res, arguments) (t.length + turn) with
          | some v => loop k (t ++ [(name, params, res, arguments, v)])
          | none => (a, t)

/-- A table as `flow run --answers` reads one: each interface's name, to its pairs of `in` and `out`. -/
def tableJson (table : Table) : Json :=
  let names := (table.map (·.1)).eraseDups
  Json.mkObj (names.map (fun name => (name, Json.arr ((table.filter (·.1 == name)).map (fun (_, params, res, arguments, v) =>
    Json.mkObj [("in", argumentsJson params arguments), ("out", v.toJson res)])).toArray)))

/-- The first call that the node's edges lack an answer for, once the node has given `out`: a guard's, then the
bind's or the each's of the one edge that holds. -/
def afterLack (wd : World) (f : Flow) (n : Node) (input out : Value) : Option Lack :=
  match out with
  | .tag tag payload =>
    if (n.gathers.isSome && tag == "Wait") || n.ends.contains tag then none
    else
      let env : Env := [("out", payload), ("in", input)]
      let es := f.edges.filter (fun e => e.src == n.name && e.onCase == tag)
      match es.find? (fun e => (guardHolds wd env e).isNone) with
      | some e => (e.guard.bind (firstUnanswered wd env)).bind (lackOf [f])
      | none =>
        match es.filter (fun e => guardHolds wd env e == some true) with
        | [e] =>
          match e.each with
          | none => (firstUnanswered wd env e.bind).bind (lackOf [f])
          | some ex =>
            match firstUnanswered wd env ex, eval wd env ex with
            | some found, _ => lackOf [f] found
            | none, some (.list elems) =>
              (elems.toList.findSome? (fun it => firstUnanswered wd (("it", it) :: env) e.bind)).bind (lackOf [f])
            | none, _ => none
        | _ => none
  | _ => none

/-- The first call a function node lacks an answer for, for an input: its transform's, then its edges'. -/
def nodeLack (wd : World) (f : Flow) (n : Node) (input : Value) : Option Lack :=
  match n.transform with
  | none => none
  | some tr =>
    match firstUnanswered wd [("in", input)] tr, eval wd [("in", input)] tr with
    | some found, _ => lackOf [f] found
    | none, some out => afterLack wd f n input out
    | none, none => none

/-- The first call that judging a supplied output lacks an answer for: the `ensures`'s, then the edges'. -/
def suppliedLack (wd : World) (f : Flow) (n : Node) (input out : Value) : Option Lack :=
  match n.ensures.bind (firstUnanswered wd [("out", out), ("in", input)]) with
  | some found => lackOf [f] found
  | none => if ensuresHolds wd n input out then afterLack wd f n input out else none

/-- The first call a run rested for want of. A run that rests at a supplied node with no answer may have had none
because the node's `ensures` calls an interface: then it is the first call that judging an answer lacks. -/
def runLack (wd : World) (flows : List Flow) (r : Run) : Option Lack :=
  match r.rest with
  | .unansweredCall _ interface params arguments => lackOf flows (interface, params, arguments)
  | .unanswered node input =>
    flows.findSome? (fun g => (g.node? node).bind (fun n =>
      if isSupplied n then
        n.ensures.bind (fun ens =>
          (((n.examples.filter (·.1 == input)).map (·.2)) ++ boundary [] (.union n.outW)).findSome? (fun o =>
            (firstUnanswered wd [("out", o), ("in", input)] ens).bind (lackOf [g])))
      else none))
  | _ => none

end Emit
