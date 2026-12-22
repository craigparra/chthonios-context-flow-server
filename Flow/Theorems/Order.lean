import Flow.Exec
/-!
Theorem 4: the order of the branches doesn't matter. At an `each` edge, the place a branch fills depends only on
that branch's own element. Running the elements in another order fills the same places in that other order, and
gathers if and only if the first order did.
-/
namespace Flow

/-- A branch whose run stops the whole run: it broke, ran out of fuel, or found no single edge. -/
def halts (run : Value → Option Run) (it : Value) : Bool :=
  match run it with
  | none => true
  | some r =>
    match r.rest with
    | .outOfFuel => true
    | .broken _ _ => true
    | .noEdge _ _ _ => true
    | _ => false

/-- The place one element fills: what its run ended with, or `none`. -/
def place (run : Value → Option Run) (it : Value) : Value :=
  match run it with
  | none => Value.none
  | some r =>
    match r.rest with
    | .ended _ tag p => Value.some (.tag tag p)
    | _ => Value.none

theorem toList_ofList : ∀ (l : List Value), (Values.ofList l).toList = l
  | [] => rfl
  | v :: rest => by simp [Values.ofList, Values.toList, toList_ofList rest]

/-- When no branch halts, each place is its own element's place, in the elements' order. -/
theorem places_filled (run : Value → Option Run) : ∀ (elems : Values),
    (∀ it ∈ elems.toList, halts run it = false) →
    ∃ ps vs, places run elems = .filled ps vs ∧ ps.toList = elems.toList.map (place run)
  | .nil, _ => ⟨.nil, [], rfl, rfl⟩
  | .cons it rest, h => by
    have hit := h it (by simp [Values.toList])
    obtain ⟨ps, vs, hps, hlist⟩ := places_filled run rest (fun x hx => h x (by simp [Values.toList, hx]))
    unfold halts at hit
    cases hr : run it with
    | none => simp [hr] at hit
    | some r =>
      simp only [hr] at hit
      cases hrest : r.rest with
      | outOfFuel => simp [hrest] at hit
      | broken a b => simp [hrest] at hit
      | noEdge a b c => simp [hrest] at hit
      | ended nd tag p =>
        exact ⟨_, _, by simp only [places, hr, hrest, hps]; rfl,
          by simp [Values.toList, place, hr, hrest, hlist]⟩
      | handedOff a b =>
        exact ⟨_, _, by simp only [places, hr, hrest, hps]; rfl,
          by simp [Values.toList, place, hr, hrest, hlist]⟩
      | waiting a =>
        exact ⟨_, _, by simp only [places, hr, hrest, hps]; rfl,
          by simp [Values.toList, place, hr, hrest, hlist]⟩
      | unanswered a b =>
        exact ⟨_, _, by simp only [places, hr, hrest, hps]; rfl,
          by simp [Values.toList, place, hr, hrest, hlist]⟩

/-- When some branch halts, the gathering doesn't happen. -/
theorem places_stops (run : Value → Option Run) : ∀ (elems : Values),
    (∃ it ∈ elems.toList, halts run it = true) → ∃ r, places run elems = .stop r
  | .nil, h => by simp [Values.toList] at h
  | .cons it rest, h => by
    by_cases hit : halts run it = true
    · unfold halts at hit
      cases hr : run it with
      | none => exact ⟨_, by simp only [places, hr]; rfl⟩
      | some r =>
        simp only [hr] at hit
        cases hrest : r.rest <;> simp [hrest] at hit <;> exact ⟨_, by simp only [places, hr, hrest]; rfl⟩
    · have hrestHalts : ∃ x ∈ rest.toList, halts run x = true := by
        obtain ⟨x, hx, hh⟩ := h
        simp only [Values.toList, List.mem_cons] at hx
        rcases hx with hx | hx
        · subst hx; exact absurd hh hit
        · exact ⟨x, hx, hh⟩
      obtain ⟨r', hr'⟩ := places_stops run rest hrestHalts
      cases hr : run it with
      | none => exact ⟨_, by simp only [places, hr]; rfl⟩
      | some r =>
        cases hrest : r.rest <;> first
          | exact ⟨_, by simp only [places, hr, hrest]; rfl⟩
          | exact ⟨_, by simp only [places, hr, hrest, hr']; rfl⟩

/-- When the branches gather, no branch halted. -/
theorem filled_none_halt (run : Value → Option Run) (elems ps : Values) (vs : List Visit)
    (h : places run elems = .filled ps vs) : ∀ it ∈ elems.toList, halts run it = false := by
  intro it hit
  cases hh : halts run it with
  | false => rfl
  | true =>
    obtain ⟨r, hr⟩ := places_stops run elems ⟨it, hit, hh⟩
    simp [hr] at h

/-- Theorem 4, first part. When the branches gather, each place holds what its own element's run gave, in the
elements' order. No place depends on another element or on when its run finished. -/
theorem exec_places (run : Value → Option Run) (elems ps : Values) (vs : List Visit)
    (h : places run elems = .filled ps vs) : ps.toList = elems.toList.map (place run) := by
  obtain ⟨q, w, hq, hql⟩ := places_filled run elems (filled_none_halt run elems ps vs h)
  have e : ps = q := (by simpa [h] using hq : ps = q ∧ vs = w).1
  rw [e, hql]

/-- Theorem 4, second part. If two lists hold the same elements in different orders, the branches gather for one exactly when
they gather for the other, and the places they fill are the same places in the matching order. -/
theorem exec_order (run : Value → Option Run) (elems elems' : Values) (hperm : elems.toList.Perm elems'.toList) :
    ((∃ ps vs, places run elems = .filled ps vs) ↔ (∃ ps vs, places run elems' = .filled ps vs)) ∧
    ∀ ps vs ps' vs', places run elems = .filled ps vs → places run elems' = .filled ps' vs' →
      ps.toList.Perm ps'.toList := by
  have key : ∀ (a b : Values), a.toList.Perm b.toList →
      (∃ ps vs, places run a = .filled ps vs) → ∃ ps vs, places run b = .filled ps vs := by
    intro a b hab ⟨ps, vs, hps⟩
    by_cases hex : ∃ it ∈ b.toList, halts run it = true
    · exfalso
      obtain ⟨it, hit, hh⟩ := hex
      obtain ⟨r, hr⟩ := places_stops run a ⟨it, hab.mem_iff.mpr hit, hh⟩
      simp [hr] at hps
    · have hall : ∀ it ∈ b.toList, halts run it = false := by
        intro it hit
        cases hh : halts run it with
        | false => rfl
        | true => exact absurd ⟨it, hit, hh⟩ hex
      obtain ⟨ps', vs', h', _⟩ := places_filled run b hall
      exact ⟨ps', vs', h'⟩
  refine ⟨⟨key elems elems' hperm, key elems' elems hperm.symm⟩, ?_⟩
  intro ps vs ps' vs' h h'
  have none_halts : ∀ (a : Values) (ps : Values) (vs : List Visit), places run a = .filled ps vs →
      ∀ it ∈ a.toList, halts run it = false := by
    intro a ps vs ha it hit
    cases hh : halts run it with
    | false => rfl
    | true =>
      obtain ⟨r, hr⟩ := places_stops run a ⟨it, hit, hh⟩
      simp [hr] at ha
  obtain ⟨q, w, hq, hql⟩ := places_filled run elems (none_halts elems ps vs h)
  obtain ⟨q', w', hq', hql'⟩ := places_filled run elems' (none_halts elems' ps' vs' h')
  have e1 : ps = q := (by simpa [h] using hq : ps = q ∧ vs = w).1
  have e2 : ps' = q' := (by simpa [h'] using hq' : ps' = q' ∧ vs' = w').1
  rw [e1, e2, hql, hql']
  exact hperm.map _

end Flow
