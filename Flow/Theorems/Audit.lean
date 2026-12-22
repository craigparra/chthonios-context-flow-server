import Flow.Theorems.Soundness
import Flow.Theorems.Structure
import Flow.Theorems.Termination
import Flow.Theorems.Order
/-! Prints what each theorem depends on. `audit.sh` reads this output. -/
#print axioms Flow.eval_sound
#print axioms Flow.hasType_iff
#print axioms Flow.checked_cases
#print axioms Flow.checked_bind
#print axioms Flow.exec_rests
#print axioms Flow.exec_places
#print axioms Flow.exec_order
