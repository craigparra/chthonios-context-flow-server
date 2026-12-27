import Flow.Trace
/-! A trace without its extra fields is the run. -/
namespace Flow

theorem tracePlaces_erase (id : String) (trun : Nat → Value → Option Trace) (run : Value → Option Run)
    (h : ∀ k it, (trun k it).map Trace.erase = run it) :
    ∀ (elems : Values) (k : Nat), (tracePlaces id trun k elems).erase = places run elems
  | .nil, _ => rfl
  | .cons it rest, k => by
    have ih := tracePlaces_erase id trun run h rest (k + 1)
    have hk := h k it
    unfold tracePlaces places
    rw [← hk]
    cases trun k it with
    | none => rfl
    | some r =>
      obtain ⟨vs, r, a⟩ := r
      rw [← ih]
      cases r <;> simp only [Option.map, Trace.erase] <;> first
        | rfl
        | (cases tracePlaces id trun (k + 1) rest <;> simp [TPlaces.erase, Trace.erase])

theorem traceProduce_erase (wd : World) (flows : List Flow) (answers : Answers) (id : String)
    (tsub : Flow → Value → Trace) (sub : Flow → Value → Run) (h : ∀ g v, (tsub g v).erase = sub g v)
    (f : Flow) (n : Node) (name : String) (input : Value) :
    (traceProduce wd flows answers id tsub f n name input).erase = produce wd flows answers sub f n name input := by
  unfold traceProduce produce
  cases n.kind with
  | function =>
    cases n.transform with
    | none => rfl
    | some tr => simp only; cases eval wd [("in", input)] tr <;> rfl
  | flow =>
    cases n.sub.bind (findFlow flows) with
    | none => rfl
    | some g =>
      simp only
      rw [← h g input]
      cases tsub g input with
      | mk vs r a => cases r <;> rfl
  | _ => simp only; cases answers f.name name input <;> rfl

theorem traceFollow_erase (wd : World) (flows : List Flow) (at_ : Place) (id : String)
    (tsub : Place → Flow → Value → Trace) (sub : Flow → Value → Run) (hs : ∀ p g v, (tsub p g v).erase = sub g v)
    (tcont : String → Value → Budget → Trace) (cont : String → Value → Budget → Run)
    (hc : ∀ d v b, (tcont d v b).erase = cont d v b)
    (f : Flow) (n : Node) (name : String) (input : Value) (budget : Budget) (v : Value) (inner : List TVisit) :
    (traceFollow wd flows at_ id tsub tcont f n name input budget v inner).erase
      = follow wd flows sub cont f n name input budget v (inner.map (·.visit)) := by
  have hv : ∀ d v b, (cont d v b).visits = (tcont d v b).visits.map (·.visit) := fun d v b => by rw [← hc]; rfl
  have hr : ∀ d v b, (cont d v b).rest = (tcont d v b).rest := fun d v b => by rw [← hc]; rfl
  unfold traceFollow follow
  cases v with
  | tag tag payload =>
    simp only
    split
    · simp [Trace.erase]
    · split
      · simp [Trace.erase]
      · cases pick wd [("out", payload), ("in", input)] (f.edges.filter (fun e => e.src == name && e.onCase == tag)) with
        | stuck en =>
          simp only
          cases (f.edges.find? (fun e => e.name == en)).bind (·.guard) <;> simp [Trace.erase]
        | notOne m => simp [Trace.erase]
        | one e =>
          simp only
          cases e.each with
          | none =>
            simp only
            cases eval wd [("out", payload), ("in", input)] e.bind with
            | none => simp [Trace.erase]
            | some w =>
              simp only
              cases e.bound with
              | none => simp [Trace.erase, hv, hr]
              | some b =>
                simp only
                split
                · cases e.otherwise <;> simp [Trace.erase, hv, hr]
                · simp [Trace.erase, hv, hr]
          | some ex =>
            simp only
            cases eval wd [("out", payload), ("in", input)] ex with
            | none => simp [Trace.erase]
            | some lv =>
            cases lv with
            | list elems =>
              cases e.via.bind (findFlow flows) with
              | none => simp [Trace.erase]
              | some g =>
              simp only
              generalize hT : tracePlaces id _ 0 elems = T
              generalize hR : places _ elems = R
              have hp : T.erase = R := by
                rw [← hT, ← hR]
                apply tracePlaces_erase
                intro k it
                cases eval wd [("it", it), ("out", payload), ("in", input)] e.bind with
                | some w => simp [hs]
                | none => simp only [Option.map_map]; rfl
              rw [← hp]
              cases T with
              | stop r => simp [TPlaces.erase, Trace.erase]
              | filled ps vs => simp [TPlaces.erase, Trace.erase, hv, hr]
            | _ => simp [Trace.erase]
  | _ => simp [Trace.erase]

theorem traceNode_erase (wd : World) (flows : List Flow) (answers : Answers) :
    ∀ (fuel : Nat) (at_ : Place) (i : Nat) (f : Flow) (name : String) (input : Value) (budget : Budget),
      (traceNode wd flows answers fuel at_ i f name input budget).erase = runNode wd flows answers fuel f name input budget
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, at_, i, f, name, input, budget => by
    have ih := traceNode_erase wd flows answers fuel
    unfold traceNode runNode
    cases f.node? name with
    | none => rfl
    | some n =>
      simp only
      split
      · rfl
      · have hp := traceProduce_erase wd flows answers s!"{at_.pre}{i}"
          (fun g v => traceNode wd flows answers fuel ⟨s!"{at_.pre}{i}/", some s!"{at_.pre}{i}", none⟩ 0 g g.start v (fullBudget g))
          (fun g v => runNode wd flows answers fuel g g.start v (fullBudget g)) (fun g v => ih _ _ g g.start v _) f n name input
        rw [← hp]
        cases traceProduce wd flows answers s!"{at_.pre}{i}"
          (fun g v => traceNode wd flows answers fuel ⟨s!"{at_.pre}{i}/", some s!"{at_.pre}{i}", none⟩ 0 g g.start v (fullBudget g))
          f n name input with
        | stop r => rfl
        | out v inner =>
          exact traceFollow_erase wd flows at_ s!"{at_.pre}{i}"
            (fun p g v => traceNode wd flows answers fuel p 0 g g.start v (fullBudget g))
            (fun g v => runNode wd flows answers fuel g g.start v (fullBudget g)) (fun p g v => ih p 0 g g.start v _)
            (traceNode wd flows answers fuel at_ (i + 1) f) (runNode wd flows answers fuel f) (fun d v b => ih at_ (i + 1) f d v b)
            f n name input budget v inner

/-- For every flow, input, world, answers and fuel, a trace without its extra fields is what `exec` gives. -/
theorem trace_erase (wd : World) (flows : List Flow) (f : Flow) (answers : Answers) (input : Value) (fuel : Nat) :
    (trace wd flows f answers input fuel).erase = exec wd flows f answers input fuel :=
  traceNode_erase wd flows answers fuel {} 0 f f.start input (fullBudget f)

end Flow
