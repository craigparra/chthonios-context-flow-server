import Flow.Theorems.Termination
import Flow.Obligations
/-!
Theorem 5: what the guards obligations buy. If each one holds, a run of a checked flow never stops for want of an
edge. With theorem 3, such a run ends, is handed off, waits at a gathering node, or stops at an effect that gave no
answer, and nothing else.
-/
namespace Flow

variable {wd : World}

/-- Every answer an effect or relation node gives keeps the node's `ensures`. -/
def KeepsEnsures (wd : World) (flows : List Flow) (answers : Answers) : Prop :=
  ∀ f ∈ flows, ∀ name n input v, f.node? name = some n → answers f.name name input = some v →
    ensuresHolds wd n input v = true

/-- For each case of each node that doesn't end the run, exactly one edge accepts each output of the case. -/
def GuardsProved (wd : World) (flows : List Flow) : Prop :=
  ∀ f ∈ flows, ∀ n ∈ f.nodes, ∀ tag, tag ∈ n.out.names → ¬ n.ends.contains tag = true → (guardGoal f n tag).HoldsIn wd

/-- The run's test of a guard and the goal's are one test. -/
theorem guardHolds_true (env : Env) (e : Edge) : (guardHolds wd env e == some true) = accepts wd env e.guard := by
  unfold guardHolds accepts givesTrue
  cases e.guard with
  | none => simp
  | some g =>
    simp only
    rcases eval wd env g with _ | (b | _ | _ | _ | _ | _ | _) <;> simp
    cases b <;> simp

theorem filter_guards (env : Env) (es : List Edge) :
    ((es.map (·.guard)).filter (accepts wd env)).length = (es.filter (fun e => guardHolds wd env e == some true)).length := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, List.filter_cons, guardHolds_true]
    split <;> simp [ih, guardHolds_true]

/-- When exactly one guard accepts, the run doesn't stop for want of an edge. -/
theorem pick_of_one {env : Env} {es : List Edge} (h : ((es.map (·.guard)).filter (accepts wd env)).length = 1)
    (matching : List String) : pick wd env es ≠ .notOne matching := by
  rw [filter_guards] at h
  unfold pick
  split
  · simp
  · split
    · simp
    · rename_i hne
      exfalso
      match hf : es.filter (fun e => guardHolds wd env e == some true) with
      | [e] => exact hne e hf
      | [] => simp [hf] at h
      | _ :: _ :: _ => simp [hf] at h

/-- What a node gives in a run is an output its goals range over. -/
theorem produce_gives {flows : List Flow} {answers : Answers} {sub : Flow → Value → Run} {f : Flow} {n : Node}
    {name : String} {input v : Value} {inner : List Visit} (hke : KeepsEnsures wd flows answers) (hf : f ∈ flows)
    (hn : f.node? name = some n) (hprod : produce wd flows answers sub f n name input = .out v inner)
    (hv : HasType v (.union n.out)) : (sourceOf n).gives wd input v := by
  unfold produce at hprod
  have answered : n.kind ≠ .function → n.kind ≠ .flow → sourceOf n = .anyOutput n.out n.ensures →
      answers f.name name input = some v → (sourceOf n).gives wd input v := by
    intro _ _ hs ha
    have hk := hke f hf name n input v hn ha
    unfold ensuresHolds at hk
    rw [hs]
    cases he : n.ensures with
    | none => simpa [Source.gives] using hv
    | some ens =>
      simp only [he] at hk
      exact ⟨hv, hk⟩
  cases hk : n.kind with
  | function =>
    simp only [hk] at hprod
    cases htr : n.transform with
    | none => simp [htr] at hprod
    | some tr =>
      simp only [htr] at hprod
      cases hev : eval wd [("in", input)] tr with
      | none => simp [hev] at hprod
      | some w =>
        simp only [hev, Step.out.injEq] at hprod
        obtain ⟨rfl, _⟩ := hprod
        simp only [sourceOf, hk, htr, Source.gives]
        exact ⟨hev, hasType_outW hv⟩
  | flow =>
    simp only [sourceOf, hk, Source.gives]
    exact hv
  | relation =>
    simp only [hk] at hprod
    cases ha : answers f.name name input with
    | none => simp [ha] at hprod
    | some w =>
      simp only [ha, Step.out.injEq] at hprod
      exact answered (by simp [hk]) (by simp [hk]) (by simp [sourceOf, hk]) (hprod.1 ▸ ha)
  | effect =>
    simp only [hk] at hprod
    cases ha : answers f.name name input with
    | none => simp [ha] at hprod
    | some w =>
      simp only [ha, Step.out.injEq] at hprod
      exact answered (by simp [hk]) (by simp [hk]) (by simp [sourceOf, hk]) (hprod.1 ▸ ha)
  | handoff =>
    simp only [hk] at hprod
    cases ha : answers f.name name input with
    | none => simp [ha] at hprod
    | some w =>
      simp only [ha, Step.out.injEq] at hprod
      exact answered (by simp [hk]) (by simp [hk]) (by simp [sourceOf, hk]) (hprod.1 ▸ ha)

theorem noGap_of_guards {flows : List Flow} {answers : Answers} (hke : KeepsEnsures wd flows answers)
    (hg : GuardsProved wd flows) : NoGap wd flows answers := by
  intro f hf sub name n input tag payload inner ct matching hn hi hprod hct hp hne
  have hgives := produce_gives hke hf hn hprod (.tag hct hp)
  obtain ⟨hmem, hname⟩ := node?_mem hn
  have h := hg f hf n hmem tag (find_names _ _ _ hct) hne
  simp only [guardGoal, Goal.HoldsIn] at h
  have h1 := h input payload hi hgives
  subst hname
  exact pick_of_one h1 matching

/-- Theorem 5. In a checked file where every guards obligation holds, a flow run from its start, with answers of
the right types that keep each node's `ensures`, never stops where no single edge accepts an output. -/
theorem exec_no_gap [wd.Fits] {flows : List Flow} {answers : Answers} {f : Flow} {s : Node} {input : Value}
    (hc : Checked flows) (hw : WellTyped flows answers) (hke : KeepsEnsures wd flows answers) (hg : GuardsProved wd flows)
    (hf : f ∈ flows) (hs : f.node? f.start = some s) (hi : HasType input s.inTy) :
    ∀ node out matching, (exec wd flows f answers input (fuel flows f)).rest ≠ .noEdge node out matching := by
  have h := exec_fine (wd := wd) (gaps := false) hc hw (fun _ => noGap_of_guards hke hg) hf hs hi
  intro node out matching heq
  simp [heq, Fine] at h

/-- A case with one edge and no guard: the edge accepts every output. -/
theorem guardGoal_single {f : Flow} {n : Node} {tag : String} (h : (edgesOn f n tag).map (·.guard) = [none]) :
    (guardGoal f n tag).HoldsIn wd := by
  simp only [guardGoal, Goal.HoldsIn, h]
  intro i p _ _
  simp [List.filter, accepts]

/-- The guards obligations that `flow check` lists are all there are to prove. -/
theorem guards_of_claims {flows : List Flow}
    (h : ∀ f ∈ flows, ∀ c ∈ claims f, c.kind = "guards" → c.goal.HoldsIn wd) : GuardsProved wd flows := by
  intro f hf n hn tag htag hend
  by_cases hone : (edgesOn f n tag).map (·.guard) = [none]
  · exact guardGoal_single hone
  · refine h f hf (guardClaim f n tag) ?_ rfl
    simp only [claims, List.mem_flatMap]
    refine ⟨n, hn, ?_⟩
    simp only [nodeClaims, List.mem_append]
    refine .inl (.inl ?_)
    simp only [guardClaims, List.mem_filterMap]
    refine ⟨tag, htag, ?_⟩
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hend
    simp [hend, hone]

end Flow
