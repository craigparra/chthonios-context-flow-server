import Flow.Theorems.World
import Tests.GoalTerm
import Flow.Proofs.Tactics
/-!
Proofs checked when the tests are built. The first three are the obligations the search leaves open in the corpus
check, which `flow_auto` proves. The last needs a step by hand.
-/
namespace Tests.Proofs
open Flow

example : (flow_goal% "examples/corpus-check.json" "corpus-check" "guards:summarise-check:Summary").Holds := by
  flow_auto

example : (flow_goal% "examples/corpus-check.json" "corpus-check" "gather:check-completion").Holds := by
  flow_auto

example : (flow_goal% "examples/corpus-check.json" "check-item" "ensures:route-item").Holds := by
  flow_auto

/-- Neither guard of the example is dead, so `flow_auto` mustn't prove that one is. -/
example : ¬ (flow_goal% "examples/corpus-check.json" "corpus-check" "never:summarised").Holds := by
  intro h
  obtain ⟨wd, hfit⟩ := World.fits_exists
  have := @h wd hfit (by simp) (.record (.cons "name" (.text "") .nil))
    (.record (.cons "passed" (.int 1) (.cons "failed" (.int 0) .nil))) (by repeat constructor) (by repeat constructor)
  flow_eval at this

/-! The fading echo. The search can't cover every list of words, and `flow_auto` can't see through a fold, so these
are proved by hand. The same proofs are stored in `examples/fading-echo.proofs.json`, which the prover's tests
check. -/

example : (flow_goal% "examples/fading-echo.json" "echo-words" "guards:fade:Echoed").Holds := by
  flow_auto

example : (flow_goal% "examples/fading-echo.json" "echo-text" "ensures:split-text").Holds := by
  flow_intro
  rename_i o text d hd s hs ho heval
  rcases hasType_opt.mp hd with rfl | ⟨dv, rfl, hdv⟩ <;> rcases hasType_opt.mp hs with rfl | ⟨sv, rfl, hsv⟩ <;>
    (try obtain ⟨dt, rfl⟩ := hasType_text.mp hdv) <;> (try obtain ⟨st, rfl⟩ := hasType_text.mp hsv) <;>
    flow_eval at heval <;> subst heval <;> flow_eval <;> simp [Text.join_split]

example : (flow_goal% "examples/fading-echo.json" "echo-words" "ensures:fade").Holds := by
  flow_intro
  rename_i o joiner sep ws hws ho heval
  obtain ⟨r, hr, rfl⟩ := eval_tag_some heval
  have inv := eval_fold_invariant (vs := ws)
    (I := fun done a => ∃ full seen ls, a = .record (.cons "full" (.text full) (.cons "seen" (.int seen)
        (.cons "lines" (.list ls) .nil)))
      ∧ ls.toList.length = (done.filter (Value.textHas (fun s => decide (0 < Text.size s)))).length)
    (by flow_eval) (by flow_eval) ⟨"", 0, .nil, rfl, rfl⟩
    (by
      rintro done a v a' hv ⟨full, seen, ls, rfl, hlen⟩ h
      obtain ⟨w, rfl⟩ := hasType_text.mp (allHave_mem _ _ hws v hv)
      flow_eval at h
      rcases Text.size_zero_or_pos w with hw | hw
      · by_cases h0 : seen = 0 <;> simp [h0, hw] at h <;> subst h <;> refine ⟨_, _, _, rfl, ?_⟩ <;>
          simp [List.filter_append, hw, hlen]
      · by_cases h0 : seen = 0 <;> simp [h0, Int.ne_of_gt hw] at h <;> subst h <;> refine ⟨_, _, _, rfl, ?_⟩ <;>
          simp [List.filter_append, hw, hlen, Values.toList]) hr
  obtain ⟨full, seen, ls, rfl, hlen⟩ := inv
  flow_eval
  rw [filterVals_eq _ (Value.textHas (fun s => decide (0 < Text.size s))) ws (by
    intro v hv
    obtain ⟨w, rfl⟩ := hasType_text.mp (allHave_mem _ _ hws v hv)
    simp)]
  simp [hlen, toList_ofList]

example : (flow_goal% "examples/fading-echo.json" "echo-words" "ensures:join").Holds := by
  flow_intro
  rename_i o sep ls hls ho heval
  obtain ⟨r, hr, rfl⟩ := eval_tag_some heval
  have inv := eval_fold_invariant (vs := ls)
    (I := fun done a => ∃ t, a = .record (.cons "text" (.text t) (.cons "lines" (.int done.length) .nil)))
    (by flow_eval) (by flow_eval) ⟨"", rfl⟩
    (by
      rintro done a v a' hv ⟨t, rfl⟩ h
      obtain ⟨w, rfl⟩ := hasType_text.mp (allHave_mem _ _ hls v hv)
      flow_eval at h
      obtain ⟨a, ha, rfl⟩ := h
      by_cases hd : done = [] <;> simp [hd] at ha <;> subst ha <;> simp [hd]) hr
  obtain ⟨t, rfl⟩ := inv
  flow_eval

/-- `flow_eval` sees through a call of an operation. -/
example (d : Int) : Flow.eval Flow.World.none [("x", Flow.Value.none)]
    (.call .default (.cons (.var "x") (.cons (.lit (.int d)) .nil))) = some (.int d) := by
  flow_eval

/-! A scalar is taken apart by its test: a sized integer is a number within its range. -/
example {v : Value} (h : HasType v (.scalar .int8)) : ∃ i, v = .int i ∧ -128 ≤ i ∧ i ≤ 127 :=
  (Scalar.holds_bounds rfl).mp (hasType_scalar.mp h)
example {v : Value} (h : HasType v (.scalar .uint16)) : ∃ i, v = .int i ∧ 0 ≤ i ∧ i ≤ 65535 :=
  (Scalar.holds_bounds rfl).mp (hasType_scalar.mp h)
example {v : Value} (h : HasType v (.scalar .decimal)) : ∃ u scale, v = .decimal u scale :=
  Scalar.holds_decimal.mp (hasType_scalar.mp h)
/-- Adding a decimal to itself is doubling it, at the same scale. -/
example (u : Int) (scale : Nat) :
    evalBin .add (.decimal u scale) (.decimal u scale) = some (.decimal (u + u) scale) := by
  simp [evalBin, Decimal.add, Decimal.align, Decimal.pow10]
example {v : Value} (h : HasType v (.scalar .date)) : ∃ i, v = .int i ∧ -719162 ≤ i ∧ i ≤ 2932896 :=
  (Scalar.holds_bounds rfl).mp (hasType_scalar.mp h)
example {v : Value} (h : HasType v (.scalar .time)) : ∃ i, v = .int i ∧ 0 ≤ i ∧ i ≤ 86399999999999 :=
  (Scalar.holds_bounds rfl).mp (hasType_scalar.mp h)
example {v : Value} (h : HasType v (.scalar .duration)) : ∃ n, v = .int n :=
  Scalar.holds_duration.mp (hasType_scalar.mp h)

/-! A map is taken apart into its entries and their order. Putting a key keeps the order. -/
example {m : Value} (h : HasType m (.map .text .int)) :
    ∃ vs, m = .list vs ∧ AllHave vs (Ty.entry .text .int) ∧ ascending vs.toList = true := hasType_map.mp h
example {vs : Values} (h : ascending vs.toList = true) (k v : Value) :
    ascending (insertK (Value.entry k v) vs.toList) = true :=
  ascending_iff.mpr (insertK_asc (ascending_iff.mp h))
example : Op.run .lookup [Value.listOf [Value.entry (.text "a") (.int 1)], .text "a"] = some (Value.some (.int 1)) := by
  decide

/-! The order's promise: the due date isn't before the day it was placed, and there are no more SKUs than lines. The
day of an instant is a date, a `UInt8` isn't negative, and putting a key adds at most one. The same proof is stored
in `examples/order.proofs.json`. -/
example : (flow_goal% "examples/order.json" "order-total" "ensures:total").Holds := by
  flow_intro
  rename_i o id hid placed hplaced ls hls terms hterms ho heval
  obtain ⟨p, rfl, hp⟩ := (Scalar.holds_bounds (by rfl)).mp hplaced
  obtain ⟨t, rfl, ht0, ht1⟩ := (Scalar.holds_bounds (by rfl)).mp hterms
  have hdate := Calendar.dateOf_holds hplaced
  by_cases hl : ls.toList = []
  · rw [eval_ite_true (by flow_eval; exact hl)] at heval
    flow_eval at heval
    subst heval
    flow_eval
    exact hl
  · rw [eval_ite_false (by flow_eval; exact hl)] at heval
    obtain ⟨r, hr, rfl⟩ := eval_tag_some heval
    obtain ⟨fs, hfs, rfl⟩ := eval_record_some hr
    obtain ⟨tv, fs1, htv, hfs1, rfl⟩ := evalFields_cons_some hfs
    obtain ⟨dv, fs2, hdv, hfs2, rfl⟩ := evalFields_cons_some hfs1
    obtain ⟨uv, fs3, huv, hfs3, rfl⟩ := evalFields_cons_some hfs2
    clear hfs hfs1 hfs2 hfs3 htv hr heval ho
    have inv := eval_fold_invariant (vs := ls)
      (I := fun done a => ∃ es, a = .list es ∧ es.toList.length ≤ done.length)
      (by flow_eval) (by flow_eval) ⟨.nil, rfl, by simp [Values.toList]⟩
      (by
        rintro done a v a' hv ⟨es, rfl, hlen⟩ h
        obtain ⟨args, hargs, hrun⟩ := eval_call_some h
        obtain ⟨a1, r1, h1, hr1, rfl⟩ := evalList_cons_some hargs
        obtain ⟨a2, r2, h2, hr2, rfl⟩ := evalList_cons_some hr1
        obtain ⟨a3, r3, h3, hr3, rfl⟩ := evalList_cons_some hr2
        flow_eval at h1 hr3
        subst h1 hr3
        simp [Op.run, Op.mono?, Op.gen?, Values.toList, Value.listOf] at hrun
        subst hrun
        refine ⟨_, rfl, ?_⟩
        have := length_insertK (a2.entry a3) es.toList
        simp [toList_ofList]
        omega) huv
    obtain ⟨es, rfl, hlen⟩ := inv
    clear huv
    flow_eval at hdv
    simp [hplaced, hdate, applyFn, Base.get, Scalar.read, Values.toList] at hdv
    by_cases hd : Scalar.date.holds (Value.int (Calendar.dateOf p + t)) = true
    · simp [hd, Base.put, Scalar.put, Scalar.raw, Value.some] at hdv
      subst hdv
      flow_eval
      simp [hplaced, hdate, hlen]
      omega
    · simp [hd, Base.put, Value.none, Value.tag0, Value.unit] at hdv
      subst hdv
      flow_eval
      simp [hplaced, hdate, hlen]


/-! Hex has two characters for each byte. The label's proof needs it: a 32-byte hash is 64 characters. -/
example (bs : List Nat) : Text.size (Bytes.toHex bs) = 2 * bs.length := Bytes.size_toHex bs
example : Op.toHex.run [.bytes [171, 205]] = some (.text "abcd") := by decide

/-! The type of an answer the world gave, without asking the world again. -/
example (wd : World) [wd.Fits] (d v : Value) (hd : Scalar.holds .bytes d = true)
    (hw : wd "hash.sha256" (.cons "data" (.scalar .bytes) .nil) (.scalar .bytes) [d] = some v) :
    HasType v (.scalar .bytes) :=
  World.fits_answer (.cons (hasType_scalar.mpr hd) .nil) rfl hw
