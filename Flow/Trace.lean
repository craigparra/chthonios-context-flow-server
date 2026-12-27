import Flow.Exec
/-!
A run with its nesting: what `exec` gives, and for each visit where in the run it was.

These functions follow `runNode` and its parts line by line. `traceNode_erase` (`Flow/Theorems/Trace.lean`) says that
without the extra fields a trace is the run.
-/
namespace Flow

/-- The run of one flow inside a run: what its visits' ids start with, the visit that started it, and which element
of an `each` edge it is for. -/
structure Place where
  pre : String := ""
  parent : Option String := none
  element : Option Nat := none

structure TVisit where
  visit : Visit
  id : String
  parent : Option String
  element : Option Nat
  /-- For a visit that took a bounded edge: the uses that edge had left. -/
  left : Option Nat
  deriving Repr

structure Trace where
  visits : List TVisit
  rest : Rest
  /-- The id of the visit the run rests at. -/
  at_ : String
  deriving Repr

def Trace.erase (t : Trace) : Run := ⟨t.visits.map (·.visit), t.rest⟩

inductive TPlaces where
  | filled (places : Values) (visits : List TVisit)
  | stop (t : Trace)

def TPlaces.erase : TPlaces → Places
  | .filled ps vs => .filled ps (vs.map (·.visit))
  | .stop t => .stop t.erase

inductive TStep where
  | out (v : Value) (inner : List TVisit)
  | stop (t : Trace)

def TStep.erase : TStep → Step
  | .out v inner => .out v (inner.map (·.visit))
  | .stop t => .stop t.erase

/-- `places`, with each element's number. `id` is the visit that took the edge. -/
def tracePlaces (id : String) (run : Nat → Value → Option Trace) : Nat → Values → TPlaces
  | _, .nil => .filled .nil []
  | k, .cons it rest =>
    match run k it with
    | none => .stop ⟨[], .broken "" "the bind of an each edge is stuck", id⟩
    | some r =>
      match r.rest with
      | .outOfFuel => .stop r
      | .broken _ _ => .stop r
      | .unansweredCall _ _ _ _ => .stop r
      | .noEdge _ _ _ => .stop r
      | .ended _ tag p =>
        match tracePlaces id run (k + 1) rest with
        | .filled ps vs => .filled (.cons (Value.some (.tag tag p)) ps) (r.visits ++ vs)
        | .stop r' => .stop ⟨r.visits ++ r'.visits, r'.rest, r'.at_⟩
      | _ =>
        match tracePlaces id run (k + 1) rest with
        | .filled ps vs => .filled (.cons Value.none ps) (r.visits ++ vs)
        | .stop r' => .stop ⟨r.visits ++ r'.visits, r'.rest, r'.at_⟩

def traceProduce (wd : World) (flows : List Flow) (answers : Answers) (id : String) (sub : Flow → Value → Trace)
    (f : Flow) (n : Node) (name : String) (input : Value) : TStep :=
  match n.kind with
  | .function =>
    match n.transform with
    | some tr =>
      match eval wd [("in", input)] tr with
      | some v => .out v []
      | none => .stop ⟨[], stuckAt wd name [("in", input)] tr "the transform is stuck", id⟩
    | none => .stop ⟨[], .broken name "a function node without a transform", id⟩
  | .flow =>
    match n.sub.bind (findFlow flows) with
    | some g =>
      let r := sub g input
      match r.rest with
      | .ended _ tag p => .out (.tag tag p) r.visits
      | _ => .stop r
    | none => .stop ⟨[], .broken name "its flow doesn't exist", id⟩
  | _ =>
    match answers f.name name input with
    | some v => .out v []
    | none => .stop ⟨[], .unanswered name input, id⟩

def traceFollow (wd : World) (flows : List Flow) (at_ : Place) (id : String) (sub : Place → Flow → Value → Trace)
    (cont : String → Value → Budget → Trace)
    (f : Flow) (n : Node) (name : String) (input : Value) (budget : Budget) (v : Value) (inner : List TVisit) : Trace :=
  let seen (edge : Option String) (left : Option Nat) (after : List TVisit) : List TVisit :=
    ⟨⟨f.name, name, input, some v, edge⟩, id, at_.parent, at_.element, left⟩ :: (inner ++ after)
  match v with
  | .tag tag payload =>
    if n.gathers.isSome && tag == "Wait" then ⟨seen none none [], .waiting name, id⟩
    else if n.ends.contains tag then ⟨seen none none [], .ended name tag payload, id⟩
    else
      match pick wd [("out", payload), ("in", input)] (f.edges.filter (fun e => e.src == name && e.onCase == tag)) with
      | .stuck en =>
        ⟨seen none none [],
          match (f.edges.find? (fun e => e.name == en)).bind (·.guard) with
          | some g => stuckAt wd name [("out", payload), ("in", input)] g s!"the guard of {en} is stuck"
          | none => .broken name s!"the guard of {en} is stuck", id⟩
      | .notOne matching => ⟨seen none none [], .noEdge name v matching, id⟩
      | .one e =>
        match e.each with
        | none =>
          match eval wd [("out", payload), ("in", input)] e.bind with
          | none =>
            ⟨seen (some e.name) none [],
              stuckAt wd name [("out", payload), ("in", input)] e.bind s!"the bind of {e.name} is stuck", id⟩
          | some w =>
            match e.bound with
            | none => let r := cont e.dst w budget; ⟨seen (some e.name) none r.visits, r.rest, r.at_⟩
            | some _ =>
              if budget e.name = 0 then
                match e.otherwise with
                | some o => let r := cont o w budget; ⟨seen (some e.name) (some 0) r.visits, r.rest, r.at_⟩
                | none => ⟨seen (some e.name) (some 0) [], .broken name s!"{e.name} has a bound and no otherwise", id⟩
              else
                let r := cont e.dst w (spend budget e.name)
                ⟨seen (some e.name) (some (budget e.name)) r.visits, r.rest, r.at_⟩
        | some ex =>
          match eval wd [("out", payload), ("in", input)] ex, e.via.bind (findFlow flows) with
          | some (.list elems), some g =>
            match tracePlaces id (fun k it =>
                match eval wd [("it", it), ("out", payload), ("in", input)] e.bind with
                | some w => some (sub ⟨s!"{id}#{k}/", some id, some k⟩ g w)
                | none =>
                  (firstUnanswered wd [("it", it), ("out", payload), ("in", input)] e.bind).map
                    (fun (interface, params, arguments) => ⟨[], .unansweredCall name interface params arguments, id⟩)) 0 elems with
            | .stop r => ⟨seen (some e.name) none r.visits, r.rest, r.at_⟩
            | .filled ps vs =>
              let r := cont e.dst (gatherInput payload ps) budget
              ⟨seen (some e.name) none (vs ++ r.visits), r.rest, r.at_⟩
          | _, _ =>
            ⟨seen (some e.name) none [],
              stuckAt wd name [("out", payload), ("in", input)] ex s!"the each of {e.name} is stuck, or its flow doesn't exist", id⟩
  | _ => ⟨seen none none [], .broken name "the output isn't a case", id⟩

/-- `runNode`, for the visit numbered `i` of the run at `at_`. -/
def traceNode (wd : World) (flows : List Flow) (answers : Answers) :
    Nat → Place → Nat → Flow → String → Value → Budget → Trace
  | 0, _, _, _, _, _, _ => ⟨[], .outOfFuel, ""⟩
  | fuel + 1, at_, i, f, name, input, budget =>
    let id := s!"{at_.pre}{i}"
    match f.node? name with
    | none => ⟨[], .broken name "no such node", id⟩
    | some n =>
      let bare : TVisit := ⟨⟨f.name, name, input, none, none⟩, id, at_.parent, at_.element, none⟩
      if n.kind = .handoff then ⟨[bare], .handedOff name input, id⟩
      else
        let sub := fun (p : Place) (g : Flow) (v : Value) => traceNode wd flows answers fuel p 0 g g.start v (fullBudget g)
        match traceProduce wd flows answers id (sub ⟨s!"{id}/", some id, none⟩) f n name input with
        | .stop r => ⟨bare :: r.visits, r.rest, r.at_⟩
        | .out v inner =>
          traceFollow wd flows at_ id sub (traceNode wd flows answers fuel at_ (i + 1) f) f n name input budget v inner

def trace (wd : World) (flows : List Flow) (f : Flow) (answers : Answers) (input : Value) (fuel : Nat) : Trace :=
  traceNode wd flows answers fuel {} 0 f f.start input (fullBudget f)

end Flow
