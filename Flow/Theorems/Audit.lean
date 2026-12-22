import Flow.Theorems.Soundness
import Flow.Theorems.Structure
import Flow.Theorems.Termination
import Flow.Theorems.Order
import Flow.Proofs.Lemmas
/-! Prints what each theorem depends on. `audit.sh` reads this output. -/
#print axioms Flow.eval_sound
#print axioms Flow.hasType_iff
#print axioms Flow.checked_cases
#print axioms Flow.checked_bind
#print axioms Flow.exec_rests
#print axioms Flow.exec_places
#print axioms Flow.exec_order
#print axioms Flow.fails_refutes
#print axioms Flow.anyVals_eq
#print axioms Flow.allVals_eq
#print axioms Flow.allHave_iff
#print axioms Flow.hasType_record
#print axioms Flow.hasType_tag
#print axioms Flow.hasType_union
