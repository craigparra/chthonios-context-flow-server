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

end Tests.Proofs
