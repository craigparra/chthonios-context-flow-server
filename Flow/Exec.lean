import Flow.Graph
import Flow.Structure
import Flow.Eval
/-!
Running a flow.

`runNode` runs depth first from one node until the run comes to rest. At an `each` edge it runs the edge's flow once
for each element, fills one place for each run, and goes on to the gathering node. It is total: it takes fuel, and a
flow that passes the checker never runs out of it or breaks (`Flow.exec_rests`).
-/
namespace Flow

/-- How a run comes to rest. -/
inductive Rest where
  /-- A node gave a case that ends the run. -/
  | ended (node tag : String) (payload : Value)
  /-- The run reached a handoff node. -/
  | handedOff (node : String) (input : Value)
  /-- A gathering node answered `Wait`: some run it gathers hasn't finished. -/
  | waiting (node : String)
  /-- An effect node gave no answer. -/
  | unanswered (node : String) (input : Value)
  /-- A provided interface has no answer for a call the node needed: the interface, its parameters and the
  arguments. A run in a world that fits never gives this. -/
  | unansweredCall (node interface : String) (params : Fields) (arguments : List Value)
  /-- No edge, or more than one, accepts the node's output. `matching` names the edges whose guards hold. -/
  | noEdge (node : String) (output : Value) (matching : List String)
  /-- The flow is malformed. A flow that passes the checker never gives this. -/
  | broken (node : String) (why : String)
  /-- The fuel ran out. A flow that passes the checker never gives this. -/
  | outOfFuel
  deriving Repr, DecidableEq

structure Visit where
  flow : String
  node : String
  input : Value
  output : Option Value
  edge : Option String
  deriving Repr

structure Run where
  visits : List Visit
  rest : Rest
  deriving Repr

/-- What an effect node answers: the flow's name, the node's name and the input, to the output. -/
abbrev Answers := String → String → Value → Option Value

/-- How many more times each bounded edge may be taken, by the edge's name. -/
abbrev Budget := String → Nat

def fullBudget (f : Flow) : Budget := fun name =>
  match f.edges.find? (fun e => e.name == name) with
  | some e => e.bound.getD 0
  | none => 0

def spend (b : Budget) (name : String) : Budget := fun x => if x == name then b x - 1 else b x

/-- The uses left across all of a flow's edges. -/
def budgetSum (f : Flow) (b : Budget) : Nat := (f.edges.map (fun e => b e.name)).sum

/-- Whether an edge's guard holds. `none` when the guard is stuck or isn't a Bool. -/
def guardHolds (wd : World) (env : Env) (e : Edge) : Option Bool :=
  match e.guard with
  | none => some true
  | some g =>
    match eval wd env g with
    | some (.bool b) => some b
    | _ => none

/-- How a run rests where an expression gave no value: for want of an answer, when that is why, and otherwise
broken. -/
def stuckAt (wd : World) (node : String) (env : Env) (e : Expr) (why : String) : Rest :=
  match firstUnanswered wd env e with
  | some (interface, params, arguments) => .unansweredCall node interface params arguments
  | none => .broken node why

inductive Pick where
  | one (e : Edge)
  | notOne (matching : List String)
  | stuck (edge : String)

/-- The one edge among `es` whose guard holds. -/
def pick (wd : World) (env : Env) (es : List Edge) : Pick :=
  match es.find? (fun e => (guardHolds wd env e).isNone) with
  | some e => .stuck e.name
  | none =>
    match es.filter (fun e => guardHolds wd env e == some true) with
    | [e] => .one e
    | matching => .notOne (matching.map (·.name))

inductive Places where
  | filled (places : Values) (visits : List Visit)
  | stop (r : Run)

/-- Runs each element, and gives one place for each: what its run ended with, or `none`. -/
def places (run : Value → Option Run) : Values → Places
  | .nil => .filled .nil []
  | .cons it rest =>
    match run it with
    | none => .stop ⟨[], .broken "" "the bind of an each edge is stuck"⟩
    | some r =>
      match r.rest with
      | .outOfFuel => .stop r
      | .broken _ _ => .stop r
      | .unansweredCall _ _ _ _ => .stop r
      | .noEdge _ _ _ => .stop r
      | .ended _ tag p =>
        match places run rest with
        | .filled ps vs => .filled (.cons (Value.some (.tag tag p)) ps) (r.visits ++ vs)
        | .stop r' => .stop ⟨r.visits ++ r'.visits, r'.rest⟩
      | _ =>
        match places run rest with
        | .filled ps vs => .filled (.cons Value.none ps) (r.visits ++ vs)
        | .stop r' => .stop ⟨r.visits ++ r'.visits, r'.rest⟩

/-- What a node gives: an output, or the run stops there. -/
inductive Step where
  | out (v : Value) (inner : List Visit)
  | stop (r : Run)

def gatherInput (payload : Value) (ps : Values) : Value :=
  Value.recordOf [("from", payload), ("results", .list ps)]

/-- What a node that isn't a handoff gives for an input. `sub` runs another flow from its start. -/
def produce (wd : World) (flows : List Flow) (answers : Answers) (sub : Flow → Value → Run)
    (f : Flow) (n : Node) (name : String) (input : Value) : Step :=
  match n.kind with
  | .function =>
    match n.transform with
    | some tr =>
      match eval wd [("in", input)] tr with
      | some v => .out v []
      | none => .stop ⟨[], stuckAt wd name [("in", input)] tr "the transform is stuck"⟩
    | none => .stop ⟨[], .broken name "a function node without a transform"⟩
  | .flow =>
    match n.sub.bind (findFlow flows) with
    | some g =>
      match (sub g input).rest with
      | .ended _ tag p => .out (.tag tag p) (sub g input).visits
      | _ => .stop (sub g input)
    | none => .stop ⟨[], .broken name "its flow doesn't exist"⟩
  | _ =>
    match answers f.name name input with
    | some v => .out v []
    | none => .stop ⟨[], .unanswered name input⟩

/-- Where the run goes once the node `name` has given `v`. `cont` goes on from another node of the same flow. -/
def follow (wd : World) (flows : List Flow) (sub : Flow → Value → Run) (cont : String → Value → Budget → Run)
    (f : Flow) (n : Node) (name : String) (input : Value) (budget : Budget) (v : Value) (inner : List Visit) : Run :=
  let seen (edge : Option String) (after : List Visit) : List Visit :=
    ⟨f.name, name, input, some v, edge⟩ :: (inner ++ after)
  match v with
  | .tag tag payload =>
    if n.gathers.isSome && tag == "Wait" then ⟨seen none [], .waiting name⟩
    else if n.ends.contains tag then ⟨seen none [], .ended name tag payload⟩
    else
      match pick wd [("out", payload), ("in", input)] (f.edges.filter (fun e => e.src == name && e.onCase == tag)) with
      | .stuck en =>
        ⟨seen none [],
          match (f.edges.find? (fun e => e.name == en)).bind (·.guard) with
          | some g => stuckAt wd name [("out", payload), ("in", input)] g s!"the guard of {en} is stuck"
          | none => .broken name s!"the guard of {en} is stuck"⟩
      | .notOne matching => ⟨seen none [], .noEdge name v matching⟩
      | .one e =>
        match e.each with
        | none =>
          match eval wd [("out", payload), ("in", input)] e.bind with
          | none =>
            ⟨seen (some e.name) [],
              stuckAt wd name [("out", payload), ("in", input)] e.bind s!"the bind of {e.name} is stuck"⟩
          | some w =>
            match e.bound with
            | none => ⟨seen (some e.name) (cont e.dst w budget).visits, (cont e.dst w budget).rest⟩
            | some _ =>
              if budget e.name = 0 then
                match e.otherwise with
                | some o => ⟨seen (some e.name) (cont o w budget).visits, (cont o w budget).rest⟩
                | none => ⟨seen (some e.name) [], .broken name s!"{e.name} has a bound and no otherwise"⟩
              else
                ⟨seen (some e.name) (cont e.dst w (spend budget e.name)).visits,
                  (cont e.dst w (spend budget e.name)).rest⟩
        | some ex =>
          match eval wd [("out", payload), ("in", input)] ex, e.via.bind (findFlow flows) with
          | some (.list elems), some g =>
            match places (fun it =>
                match eval wd [("it", it), ("out", payload), ("in", input)] e.bind with
                | some w => some (sub g w)
                | none =>
                  (firstUnanswered wd [("it", it), ("out", payload), ("in", input)] e.bind).map
                    (fun (interface, params, arguments) => ⟨[], .unansweredCall name interface params arguments⟩)) elems with
            | .stop r => ⟨seen (some e.name) r.visits, r.rest⟩
            | .filled ps vs =>
              ⟨seen (some e.name) (vs ++ (cont e.dst (gatherInput payload ps) budget).visits),
                (cont e.dst (gatherInput payload ps) budget).rest⟩
          | _, _ =>
            ⟨seen (some e.name) [],
              stuckAt wd name [("out", payload), ("in", input)] ex s!"the each of {e.name} is stuck, or its flow doesn't exist"⟩
  | _ => ⟨seen none [], .broken name "the output isn't a case"⟩

/-- Runs from the node `name` of `f` until the run rests. -/
def runNode (wd : World) (flows : List Flow) (answers : Answers) : Nat → Flow → String → Value → Budget → Run
  | 0, _, _, _, _ => ⟨[], .outOfFuel⟩
  | fuel + 1, f, name, input, budget =>
    match f.node? name with
    | none => ⟨[], .broken name "no such node"⟩
    | some n =>
      if n.kind = .handoff then ⟨[⟨f.name, name, input, none, none⟩], .handedOff name input⟩
      else
        match produce wd flows answers (fun g v => runNode wd flows answers fuel g g.start v (fullBudget g)) f n name input with
        | .stop r => ⟨⟨f.name, name, input, none, none⟩ :: r.visits, r.rest⟩
        | .out v inner =>
          follow wd flows (fun g v => runNode wd flows answers fuel g g.start v (fullBudget g))
            (runNode wd flows answers fuel f) f n name input budget v inner

/-- The most fuel one flow needs on its own: every bound spent, at every rank. -/
def cap (f : Flow) : Nat := budgetSum f (fullBudget f) * (maxRank f + 1) + maxRank f + 1

def maxCap (flows : List Flow) : Nat := (flows.map cap).foldl max 0

/-- Enough fuel to run `f`: its own needs, and those of every flow it runs, however deep. -/
def fuel (flows : List Flow) (f : Flow) : Nat := flowRankOf flows f.name * maxCap flows + cap f

/-- Runs `f` from its start node. -/
def exec (wd : World) (flows : List Flow) (f : Flow) (answers : Answers) (input : Value) (fuel : Nat) : Run :=
  runNode wd flows answers fuel f f.start input (fullBudget f)

/-- Answers each effect node with its first example whose input is the one given. An example is an answer only when
it is seen to keep the node's `ensures` in this world: `flow check` doesn't hold an example to an `ensures` that
calls a provided interface, so a run mustn't take one on trust. -/
def exampleAnswers (wd : World) (flows : List Flow) : Answers := fun flow node input =>
  ((findFlow flows flow).bind (fun f => f.node? node)).bind (fun n =>
    (n.examples.find? (fun ex => ex.1 == input && ensuresHolds wd n ex.1 ex.2)).map (·.2))

/-- One step of a function node: its output, and the edge it takes. `none` for any other kind of node. -/
def stepNode (wd : World) (f : Flow) (name : String) (input : Value) : Option (Value × Option String) :=
  match f.node? name with
  | none => none
  | some n =>
    match n.kind, n.transform with
    | .function, some tr =>
      match eval wd [("in", input)] tr with
      | some (.tag tag payload) =>
        if (n.gathers.isSome && tag == "Wait") || n.ends.contains tag then some (.tag tag payload, none)
        else
          match pick wd [("out", payload), ("in", input)] (f.edges.filter (fun e => e.src == name && e.onCase == tag)) with
          | .one e => some (.tag tag payload, some e.name)
          | _ => some (.tag tag payload, none)
      | _ => none
    | _, _ => none

end Flow
