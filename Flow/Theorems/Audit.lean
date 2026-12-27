import Flow.Theorems.Soundness
import Flow.Theorems.Structure
import Flow.Theorems.Termination
import Flow.Theorems.Order
import Flow.Proofs.Lemmas
import Flow.Theorems.Guards
import Flow.Theorems.Text
import Flow.Theorems.World
import Flow.Theorems.Refute
import Flow.Theorems.Trace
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
#print axioms Flow.exec_no_gap
#print axioms Flow.guards_of_claims
#print axioms Flow.eval_fold_invariant
#print axioms Flow.Op.sound
#print axioms Flow.Text.join_split
#print axioms Flow.Text.split_ne_nil
#print axioms Flow.Ty.inhabited_sound
#print axioms Flow.World.fits_exists
#print axioms Flow.eval_calls_nil
#print axioms Flow.refuted_not_holds
#print axioms Flow.guards_of_holds
#print axioms Flow.trace_erase
