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
  have := h (.record (.cons "name" (.text "") .nil))
    (.record (.cons "passed" (.int 1) (.cons "failed" (.int 0) .nil))) (by repeat constructor) (by repeat constructor)
  revert this
  decide

/-! The fading echo. The search can't cover every list of words, and `flow_auto` can't see through a fold, so its two
`ensures` are proved by hand, each with an invariant of the fold. The same proofs are stored in
`examples/fading-echo.proofs.json`, which the prover's tests check. -/

example : (flow_goal% "examples/fading-echo.json" "fading-echo" "guards:fade:Echoed").Holds := by
  flow_auto

example : (flow_goal% "examples/fading-echo.json" "fading-echo" "ensures:fade").Holds := by
  flow_intro
  rename_i o joiner sep ws hws ho heval
  obtain ⟨r, hr, rfl⟩ := eval_tag_some heval
  have inv := eval_fold_invariant (vs := ws)
    (I := fun done a => ∃ full ls, a = .record (.cons "full" (.text full) (.cons "lines" (.list ls) .nil))
      ∧ ls.toList.length = done.length)
    (by flow_eval) (by flow_eval) ⟨"", .nil, rfl, rfl⟩
    (by
      rintro done a v a' hv ⟨full, ls, rfl, hlen⟩ h
      obtain ⟨w, rfl⟩ := hasType_text.mp (allHave_mem _ _ hws v hv)
      flow_eval at h
      by_cases hd : ls.toList = [] <;> simp [hd] at h <;> subst h <;>
        exact ⟨_, _, rfl, by simp [Values.toList, hlen]⟩) hr
  obtain ⟨full, ls, rfl, hlen⟩ := inv
  flow_eval
  simp [hlen]

example : (flow_goal% "examples/fading-echo.json" "fading-echo" "ensures:join").Holds := by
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

end Tests.Proofs

/-- `flow_eval` sees through a call of an operation. -/
example (d : Int) : Flow.eval [("x", Flow.Value.none)]
    (.call .default (.cons (.var "x") (.cons (.lit (.int d)) .nil))) = some (.int d) := by
  flow_eval
