import Flow.Theorems.Soundness
import Flow.Theorems.Structure
/-! Prints what each theorem depends on. `audit.sh` reads this output. -/
#print axioms Flow.eval_sound
#print axioms Flow.hasType_iff
#print axioms Flow.checked_cases
#print axioms Flow.checked_bind
