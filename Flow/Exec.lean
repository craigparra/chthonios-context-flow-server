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
def guardHolds (env : Env) (e : Edge) : Option Bool :=
  match e.guard with
  | none => some true
  | some g =>
    match eval env g with
    | some (.bool b) => some b
    | _ => none

inductive Pick where
  | one (e : Edge)
  | notOne (matching : List String)
  | stuck (edge : String)

/-- The one edge among `es` whose guard holds. -/
def pick (env : Env) (es : List Edge) : Pick :=
  match es.find? (fun e => (guardHolds env e).isNone) with
  | some e => .stuck e.name
  | none =>
    match es.filter (fun e => guardHolds env e == some true) with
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

/-- Runs from the node `name` of `f` until the run rests. -/
def runNode (flows : List Flow) (answers : Answers) : Nat → Flow → String → Value → Budget → Run
  | 0, _, _, _, _ => ⟨[], .outOfFuel⟩
  | fuel + 1, f, name, input, budget =>
    match f.node? name with
    | none => ⟨[], .broken name "no such node"⟩
    | some n =>
      if n.kind = .handoff then ⟨[⟨f.name, name, input, none, none⟩], .handedOff name input⟩
      else
        let step : Step :=
          match n.kind with
          | .function =>
            match n.transform with
            | some tr =>
              match eval [("in", input)] tr with
              | some v => .out v []
              | none => .stop ⟨[], .broken name "the transform is stuck"⟩
            | none => .stop ⟨[], .broken name "a function node without a transform"⟩
          | .flow =>
            match n.sub.bind (findFlow flows) with
            | some g =>
              let r := runNode flows answers fuel g g.start input (fullBudget g)
              match r.rest with
              | .ended _ tag p => .out (.tag tag p) r.visits
              | _ => .stop r
            | none => .stop ⟨[], .broken name "its flow doesn't exist"⟩
          | _ =>
            match answers f.name name input with
            | some v => .out v []
            | none => .stop ⟨[], .unanswered name input⟩
        match step with
        | .stop r => ⟨⟨f.name, name, input, none, none⟩ :: r.visits, r.rest⟩
        | .out v inner =>
          let seen (edge : Option String) (after : List Visit) : List Visit :=
            ⟨f.name, name, input, some v, edge⟩ :: (inner ++ after)
          match v with
          | .tag tag payload =>
            if n.gathers.isSome && tag == "Wait" then ⟨seen none [], .waiting name⟩
            else if n.ends.contains tag then ⟨seen none [], .ended name tag payload⟩
            else
              let env : Env := [("out", payload), ("in", input)]
              match pick env (f.edges.filter (fun e => e.src == name && e.onCase == tag)) with
              | .stuck en => ⟨seen none [], .broken name s!"the guard of {en} is stuck"⟩
              | .notOne matching => ⟨seen none [], .noEdge name v matching⟩
              | .one e =>
                match e.each with
                | none =>
                  match eval env e.bind with
                  | none => ⟨seen (some e.name) [], .broken name s!"the bind of {e.name} is stuck"⟩
                  | some w =>
                    match e.bound with
                    | none =>
                      let r := runNode flows answers fuel f e.dst w budget
                      ⟨seen (some e.name) r.visits, r.rest⟩
                    | some _ =>
                      if budget e.name = 0 then
                        match e.otherwise with
                        | some o =>
                          let r := runNode flows answers fuel f o w budget
                          ⟨seen (some e.name) r.visits, r.rest⟩
                        | none => ⟨seen (some e.name) [], .broken name s!"{e.name} has a bound and no otherwise"⟩
                      else
                        let r := runNode flows answers fuel f e.dst w (spend budget e.name)
                        ⟨seen (some e.name) r.visits, r.rest⟩
                | some ex =>
                  match eval env ex, e.via.bind (findFlow flows) with
                  | some (.list elems), some g =>
                    match places (fun it =>
                        match eval (("it", it) :: env) e.bind with
                        | some w => some (runNode flows answers fuel g g.start w (fullBudget g))
                        | none => none) elems with
                    | .stop r => ⟨seen (some e.name) r.visits, r.rest⟩
                    | .filled ps vs =>
                      let r := runNode flows answers fuel f e.dst (gatherInput payload ps) budget
                      ⟨seen (some e.name) (vs ++ r.visits), r.rest⟩
                  | _, _ => ⟨seen (some e.name) [], .broken name s!"the each of {e.name} is stuck, or its flow doesn't exist"⟩
          | _ => ⟨seen none [], .broken name "the output isn't a case"⟩

/-- The most fuel one flow needs on its own: every bound spent, at every rank. -/
def cap (f : Flow) : Nat := budgetSum f (fullBudget f) * (maxRank f + 1) + maxRank f + 1

def maxCap (flows : List Flow) : Nat := (flows.map cap).foldl max 0

/-- Enough fuel to run `f`: its own needs, and those of every flow it runs, however deep. -/
def fuel (flows : List Flow) (f : Flow) : Nat := flowRankOf flows f.name * maxCap flows + cap f

/-- Runs `f` from its start node. -/
def exec (flows : List Flow) (f : Flow) (answers : Answers) (input : Value) (fuel : Nat) : Run :=
  runNode flows answers fuel f f.start input (fullBudget f)

/-- Answers each effect node with its first example whose input is the one given. -/
def exampleAnswers (flows : List Flow) : Answers := fun flow node input =>
  ((findFlow flows flow).bind (fun f => f.node? node)).bind (fun n =>
    (n.examples.find? (fun ex => ex.1 == input)).map (·.2))

/-- One step of a function node: its output, and the edge it takes. `none` for any other kind of node. -/
def stepNode (f : Flow) (name : String) (input : Value) : Option (Value × Option String) :=
  match f.node? name with
  | none => none
  | some n =>
    match n.kind, n.transform with
    | .function, some tr =>
      match eval [("in", input)] tr with
      | some (.tag tag payload) =>
        if (n.gathers.isSome && tag == "Wait") || n.ends.contains tag then some (.tag tag payload, none)
        else
          match pick [("out", payload), ("in", input)] (f.edges.filter (fun e => e.src == name && e.onCase == tag)) with
          | .one e => some (.tag tag payload, some e.name)
          | _ => some (.tag tag payload, none)
      | _ => none
    | _, _ => none

end Flow
