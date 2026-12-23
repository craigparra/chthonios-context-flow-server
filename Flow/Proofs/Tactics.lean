import Flow.Proofs.Lemmas
/-!
Tactics for proving a goal.

- `flow_intro` unfolds what the goal says, introduces the input and the output, and takes each typed value apart as far
  as its type fixes its shape: a record into its fields, a Bool, an Int or a Text into its Lean value, a list into its
  elements and the fact that each has the element type, a scalar into the fact that its test accepts it
  (`Scalar.holds_bounds` then gives a sized integer as a number within its range), a map or a set into its
  elements and the fact that they are in order. A union is left whole. Name what it introduces with
  `rename_i`.
- `flow_eval` evaluates the flow language's expressions in the goal as far as the values allow. `flow_eval at h`
  does so in a hypothesis.
- `flow_auto` does both and then tries to finish with arithmetic and by cases. The checker tries it on every
  obligation the search leaves open.
-/
namespace Flow

macro "flow_intro" : tactic => `(tactic|
  (set_option linter.unusedSimpArgs false in
   (try simp only [Goal.Holds, Goal.HoldsIn, Source.gives, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]) <;>
   (try simp [hasType_bool, hasType_int, hasType_text, hasType_opaque, hasType_list, hasType_unit,
      hasType_record, hasType_tag, hasType_scalar, hasType_map, hasType_set, Fields.find?]) <;> intros <;> subst_vars))

syntax "flow_eval" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| flow_eval $[$loc]?) => `(tactic|
    (set_option linter.unusedSimpArgs false in
     try simp [eval, evalBin, evalFields, evalList, evalArms, List.lookup, VFields.find?, givesTrue, accepts, guardEnv,
       filled, anyVals_eq, allVals_eq, length_eq, List.filter_cons, Value.none, Value.some, Value.tag0, Value.unit,
       Values.toList, Values.append, Values.length, Op.run, Op.mono?, Op.gen?, Gen.run, optValue, applyFn, Base.get, Base.put, textsOf, intsOf,
       Value.listOf, Values.ofList, textsOf_ofList, intsOf_ofList, toList_ofList,
       getAll_text, getAll_int, putAll_eq, getAll, Scalar.put, Scalar.raw, Scalar.read, insertAll] $[$loc]?))

/-- Closes a goal by arithmetic, by simplifying with the hypotheses, by `grind`, or by cases on each `if` and
`match` and then those. -/
macro "flow_finish" : tactic => `(tactic|
  first
    | omega
    | (subst_vars; simp_all; done)
    | grind
    | ((repeat' split) <;> first | omega | (simp_all; done) | (simp_all; omega) | (simp_all; grind) | grind))

/-- Evaluates the goal alone first. Only if that doesn't finish does it evaluate the hypotheses too, because a
hypothesis about a transform that folds over a list is slow to evaluate and seldom needed. -/
macro "flow_auto" : tactic => `(tactic|
  first
    | (flow_intro <;> flow_eval <;> flow_finish)
    | (flow_intro <;> flow_eval at * <;> flow_finish))

end Flow
