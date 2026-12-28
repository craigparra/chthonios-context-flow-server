# The theorems

What is proved about the language itself, and what isn't.

Lean proves these things about the language, once, for every flow. They are in [Flow/Theorems/](../Flow/Theorems/).
`./audit.sh` checks that none of them depends on an unproved step.

Each is about every **world**: what each provided interface answers. `World.Fits wd` says that the world answers
every call with a value of the call's result type. `World.fits_exists` proves that such a world exists, so a theorem
about every one of them isn't about nothing. It rests on `Ty.inhabited_sound`: the checker refuses a provided
interface whose result type has no value.

0. **A counterexample is one.** `refuted_not_holds`: when the search reports a counterexample to an obligation, the
   statement a proof would prove, `Goal.Holds goal []`, is false. So `refuted` is never wrong. The search looks only
   at an obligation that calls no provided interface, and `eval_calls_nil` proves that such an expression gives the
   same value in every world. `fails_refutes` is the same for one world.
1. **A well-typed expression always gives a value of its type.** `eval_sound`: in a world that fits, if
   `typeOf ctx expect e = .ok t` and the environment has the types `ctx` says, then `eval wd env e = some v` for
   some `v` with `HasType v t`.
   `hasType_iff` says that the checker's test for "this value has this type" is exactly `HasType`.
   `Op.sound` is the part for the [operations](language.md#operations): a call whose arguments have the types the operation
   takes has a value of the type it gives.
2. **Every case goes somewhere, and every bind fits.** `checked_cases`: in a checked file, each case of each node
   either ends the run or has an edge. `checked_bind`: in a world that fits, on a plain edge, `bind` gives a value
   of the next node's input type, whatever well-typed output and input it is given.
3. **A checked flow comes to rest.** `exec_rests`: in a world that fits, in a checked file, a flow run from its
   start on an input of its type, with answers of the right types, and with the fuel `fuel flows f`, never rests at
   `outOfFuel`, never rests at `broken`, and never rests for want of a provided interface's answer. A run given a
   file of answers is in a world that answers only what the file holds, which doesn't fit, so such a run may rest
   `unanswered`. It still never rests at `broken` or takes a wrong edge for want of an answer: `flow run` names the
   call. That last part is tested and not proved. The proof also shows that a run that ends carries a value of the type the flow declares.
4. **The order of the branches doesn't matter.** `exec_places`: at an `each` edge, when the branches gather, each
   place holds what its own element's run gave, in the elements' order. No place depends on another element or on
   when its run finished. `exec_order`: for the same elements in another order, the branches gather exactly when
   they did before, and the places are the same places reordered.

5. **Proved guards leave no gap.** `exec_no_gap`: in a world that fits, in a checked file where every `guards`
   obligation holds in that world, a flow run from its start, with answers of the right types that keep each node's
   `ensures`, never rests at `noEdge`. `guards_of_holds` says that what `flow check` proves is enough: when each
   `guards` obligation holds as a proof proves it, the guards are proved in every world that fits and keeps each
   contract the flows declare.
   With theorem 3, such a run ends, is handed off, waits at a gathering node, or stops at an effect that gave no
   answer, and nothing else. `guards_of_claims` says that the `guards` obligations `flow check` lists are all there
   are: a case it lists none for has one edge with no guard.

   A value of a scalar type is one its test, `Scalar.holds`, accepts, and each operation is proved to give such a
   value: `to_int8` never gives a number outside `Int8`, and `add_days` never a day outside the calendar. A map's
   entries and a set's elements are in the order of their keys, each once, as part of having the type. `insertK_asc`
   in [Flow/Theorems/Keys.lean](../Flow/Theorems/Keys.lean) proves that `put` and `add` keep that order, so two maps
   with the same entries are the same value.

6. **Joining what `split` gives, gives the text back.** `Text.join_split`: `join(split(t, d), d) == t` for every text
   and every delimiter. `Text.split_ne_nil`: `split` never gives an empty list.

7. **A trace is the run.** `trace_erase`: for every flow, input, world, answers and fuel, what `flow trace` works from,
   without the fields it adds, is what `flow run` works from: the same visits and the same rest. What each guard gave,
   the next node and what is pending are worked out from the visits, and are tested and not proved.

"Checked" means that `faultsOf` finds no fault in any flow of the file, which is what `flow check` reports.

These limits are worth knowing:

- **A contract is assumed.** Every theorem and every proof about a flow that calls a provided interface is about
  the worlds that keep its contract. Nothing here shows that an implementation does. A contract nothing can meet
  makes the obligations that rest on it provable, and theorem 5 then says nothing, because no world keeps it.
- The theorems changed their statements when provided interfaces were added, on 23 December 2026: each gained the
  world, and theorems 1, 2 (second part), 3 and 5 gained "in a world that fits". For a flow that calls no provided
  interface they say what they said before, by `eval_calls_nil`.
- Theorem 3 alone doesn't rule out `noEdge`. Whether exactly one guard accepts each output depends on what the
  guards say, so it is a `guards` obligation for each flow, and theorem 5 says what proving it buys.
- Theorem 5 takes the obligations as proved. `flow check` shows that by the search, by `flow_auto` or by a stored
  proof. No theorem says that the search's `proved`, every value tried, is right: that rests on the enumeration
  giving every value of a finite type, which is tested and not proved.
- Theorem 5 asks that an effect's answers keep its `ensures`. [`judge`](commands.md#judge-an-output) is what holds real code
  to that.
- Theorem 4 is about the places, not the whole run. The gathering node sees the places in order, so a transform that
  depends on that order can give a different answer. None of the list operations lets it reorder, but `fold` can
  tell orders apart.
- Theorem 4 holds because a node's answer depends only on its input. An effect whose answer depends on what ran
  before it, or on when, is outside what the language describes.
- Theorem 3's proof shows that a run that ends carries a value of the type the flow declares, but the statement of
  `exec_rests` doesn't say so.
