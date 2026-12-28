# Check, prove and run a flow

The commands of the program `flow`, for flows in a file. [Emit a flow as software](emit.md) covers `flow emit`, and
[the service](service.md) answers the same for flows stored in Chthonios.

- [Check a flow](#check-a-flow)
- [Prove an obligation](#prove-an-obligation)
- [Run a flow](#run-a-flow)
- [Step a node](#step-a-node)
- [Judge an output](#judge-an-output)
- [Outline a flow](#outline-a-flow)
- [Trace a run](#trace-a-run)

## Check a flow

```bash
docker run --rm chthonios/context-flow-server:unstable check /examples/corpus-check.json
```

The image carries the example, [examples/corpus-check.json](../examples/corpus-check.json): the corpus check written as
two flows. The command prints, for each flow in the file:

```text
flow check-item: sound
  proved   ensures route-item: for every in, with out the transform's output: out == in
           by flow_auto

flow corpus-check: sound
  proved   gather check-completion: for every in where no place of in.results is none: the output isn't Wait
           by flow_auto
  proved   guards summarise-check: for every out of case Summary: exactly one of (0 < out.passed + out.failed), (out.passed + out.failed <= 0)
           by flow_auto
```

A flow is one of three things:

| Status | Meaning |
|---|---|
| `unsound` | The structure has a fault, or an obligation has a counterexample. Don't run it |
| `open` | The structure is right, and [the theorems](theorems.md) hold of it. Some obligation is neither proved nor refuted |
| `sound` | The structure is right and every obligation is proved |

The lines under a flow are:

- **`fault`**: something the structure gets wrong, such as a bind of the wrong type or a cycle with no bound.
- **`refuted`**: an obligation with a counterexample, printed as the node's input and output.
- **`open`**: an obligation that held for every value tried and that nothing proved. The line says how many values,
  and whether the search stopped at its cap of 10,000. Each stored proof that was tried and failed is listed with
  the first line of Lean's reason.
- **`proved`**: an obligation that holds for every value, with how it was shown. See
  [Prove an obligation](#prove-an-obligation).
- **`note`**: a node that can't be reached from the start, an edge whose guard is proved never to hold, or a stored
  proof that wasn't used.

There are three kinds of obligation:

| Kind | What must hold |
|---|---|
| `guards` | Every output of a case is accepted by exactly one of the edges that leave on it |
| `gather` | A gathering node doesn't answer `Wait` once every place is filled |
| `ensures` | A function node's transform keeps the node's `ensures` |

The search trusts two things it can't check. An `effect` or `relation` node may give any output of its type that
meets its `ensures`: [`judge`](#judge-an-output) is what holds real code to that. And a `flow` node
may give any output of its type, so it takes no `ensures` of its own.

`--bound N` sets how large the values tried are, and defaults to 3. `--json` prints the same as JSON, where each
obligation also has `lean`, its statement as Lean prints it. `--no-prove` stops after the search. The command exits
with 0, with 1 if any flow is unsound, and with 2 if the file can't be read.

To see a refutation, check one of the broken flows in [examples/broken/](../examples/broken/):

```bash
docker run --rm chthonios/context-flow-server:unstable check /examples/broken/guards-gap.json
```

To check a file of your own, mount its folder:

```bash
docker run --rm -v "$PWD:/work" chthonios/context-flow-server:unstable check /work/my-flow.json
```

## Prove an obligation

The search can't try every list or every number, so it leaves most obligations `open`. Lean then settles them, in
this order:

1. **Every value was tried.** The type has finitely many values and the search covered them.
2. **`flow_auto`.** A tactic that takes the typed values apart, evaluates the expressions and finishes with
   arithmetic and by cases. It is tried on every obligation the search leaves open.
3. **A stored proof.** Tactics that a person or a model wrote for one obligation.

A stored proof is the text that follows `by` in a Lean proof. A proofs file names each one:

```json
{ "proofs": [ { "name": "fade-says-each-word-once", "flow": "echo-words", "obligation": "ensures:fade",
                "lean": "flow_intro\n…" } ] }
```

The second example, [examples/fading-echo.json](../examples/fading-echo.json), is two flows and needs three proofs.

- **`echo-text`** takes a text, a delimiter and a separator. It splits the text and runs `echo-words`. It promises
  that joining the pieces gives the text back, so no delimiter is lost: two together stay two.
- **`echo-words`** takes the pieces, where an empty piece isn't a word. It says the text, then the text up to each
  earlier word, until one word is left. It promises one line for each word.

```bash
docker run --rm chthonios/context-flow-server:unstable run /examples/fading-echo.json echo-text /examples/echo-text-in.json
```

The input is `{"text": "one  two three"}`, with two spaces after `one`, and the run ends with `one  two three`,
`one  two` and `one` on three lines.

`echo-words` folds over a list, which `flow_auto` can't see through, so each of its `ensures` has a proof with an
invariant of the fold. `echo-text`'s follows from the theorem that `join` undoes `split`. The proofs are in
[examples/fading-echo.proofs.json](../examples/fading-echo.proofs.json):

```bash
docker run --rm chthonios/context-flow-server:unstable check /examples/fading-echo.json \
  --proofs /examples/fading-echo.proofs.json
```

```text
flow echo-words: sound
  proved   guards fade: for every out of case Echoed: exactly one of (0 < length(out.lines)), (length(out.lines) <= 0)
           by flow_auto
  proved   ensures fade: for every in, with out the transform's output: match out { Echoed e => length(e.lines) == length(filter(in.words, w => 0 < size(w))) }
           by the proof fade-says-each-word-once
  proved   ensures join: for every in, with out the transform's output: match out { Spoken s => s.lines == length(in.lines) }
           by the proof join-counts-its-lines

flow echo-text: sound
  proved   ensures split-text: for every in, with out the transform's output: match out { Pieces p => join(p.words, p.joiner) == in.text }
           by the proof join-undoes-split
```

Without `--proofs` the three `ensures` are `open`.

The fourth example, [examples/loan-approval.json](../examples/loan-approval.json), decides a loan by an invented policy. It
declines an application with every rule it breaks, approves one that breaks none up to 50,000, and hands a larger one
to a credit officer. It promises that an approval meets the policy, that a refusal names exactly the rules broken, and
that every eligible loan goes exactly one way. Its proofs are in
[examples/loan-approval.proofs.json](../examples/loan-approval.proofs.json):

```bash
docker run --rm chthonios/context-flow-server:unstable check /examples/loan-approval.json \
  --proofs /examples/loan-approval.proofs.json
docker run --rm chthonios/context-flow-server:unstable run /examples/loan-approval.json loan-approval \
  /examples/loan-approval-in.json
```

To write a proof, print what it must prove, then try your tactics until they pass:

```bash
docker run --rm chthonios/context-flow-server:unstable goal /examples/fading-echo.json echo-words ensures:fade
docker run --rm -v "$PWD:/work" chthonios/context-flow-server:unstable \
  prove /examples/fading-echo.json echo-words ensures:fade /work/my-tactics.lean
```

`prove` prints `{"ok": true, …}` or `{"ok": false, "reason": …}` with Lean's error, which shows the goal that is left.
An obligation's name is its `id` in `check --json`. `never:<edge>` names the claim that an edge's guard never holds:
a proof of it marks the edge as never taken.

The tactics and lemmas a proof can use are in [Flow/Proofs/](../Flow/Proofs/):

| Name | What it does |
|---|---|
| `flow_intro` | Unfolds the statement, introduces the input and output, and takes each typed value apart: a record into its fields, a Bool, Int or Text into its Lean value, a list into its elements. Name what it introduces with `rename_i` |
| `flow_eval`, `flow_eval at h` | Evaluates the flow language's expressions as far as the values allow |
| `flow_auto` | Both, then arithmetic and cases |
| `eval_tag_some` | From "the transform gave this case", the payload's value |
| `eval_fold_invariant` | A property of a `fold`, from one that holds at the start and that each step keeps |
| `eval_ite_true`, `eval_ite_false`, `eval_record_some`, `evalFields_cons_some`, `eval_call_some`, `evalList_cons_some` | One step of an `if`, a record or a call, so that a proof can take a transform apart without evaluating all of it |
| `hasType_scalar`, `Scalar.holds_bounds`, `Scalar.holds_int`, `Scalar.holds_decimal` and their kin | What a value of a scalar type is: a number within its bounds, a decimal, text that passed its test |
| `hasType_map`, `hasType_set`, `ascending_iff`, `insertK_asc`, `length_insertK` | A map as its entries in order, and that `put` and `add` keep the order and add at most one |
| `Decimal.le_at`, `Decimal.lt_at`, `Decimal.at_add`, `Decimal.at_sub`, `Decimal.lt_eq_not_le` | Decimals of different scales as whole numbers at one scale, so that `omega` can finish, and that `<` and `<=` leave no gap |
| `Calendar.dateOf_holds` | That the day of an instant is a date |
| `eval_provided_some` | One step of a call of a provided interface: its arguments' values, and that the world answered |
| `World.fits_call`, `World.fits_answer` | That the world answers a call with a value of the result type, and that an answer it gave has that type |
| `World.meets_call` | What a contract says of an answer, from the hypothesis that the world keeps the contract |
| `allHave_mem`, `hasType_text`, `hasType_union`, `hasType_opt` and their kin | What a typed value is |
| `filterVals_eq` | What a `filter` keeps, from a Lean test that agrees with the flow's on every element |
| `Text.join_split`, `Text.length_split_pos` | That `join` undoes `split`, and that `split` gives at least one piece |
| `length_takeL`, `length_dropL`, `length_sortL`, `length_distinctL`, `length_filterVals` | The lengths of what the list operations give |
| `Bytes.size_toHex` | That hex has two characters for each byte |

### What makes a proof count

- **The program states what is proved.** It builds the statement from the stored flow, as
  `Goal.Holds goal assumes`. The proof supplies only tactics, so it can't choose its statement. `Goal.Holds` is
  defined with `eval`, the evaluator that runs a flow.
- **The statement is about every world.** `Goal.Holds goal assumes` says that the goal holds in every world that
  fits, `World.Fits`, and keeps each contract in `assumes`, `World.Meets`. The program takes `assumes` from the
  declarations of the interfaces the obligation calls. A proof can't pick the world, add a contract, or say what an
  interface answers. For a flow that calls no provided interface, `assumes` is empty and the world changes nothing.
- **Lean's kernel checks it.** Whatever the tactics produce is replayed through the kernel, starting from the
  library as it was built. A tactic can't talk the kernel round.
- **Only the three standard axioms.** A proof that rests on `sorry`, on a new axiom or on the compiler is refused.
  The program reads every lemma the proof uses or makes, to its end, so a `sorry` put inside a lemma is found too.
- **A change to the flow is a change to the statement.** A proof is checked again on every check, against the flow
  as it is now. One that no longer fits stops counting, and the obligation is `open` again with Lean's reason.
- **A proof never makes a flow unsound.** One that fails is listed, and the obligation stays `open`.

What is trusted: Lean's kernel, the definition of `eval` and `Goal.Holds`, the compiled code that reads a flow
and builds its goals, and every contract a check lists as `assumed`.

A proof is parsed as one term, so it can't hold a command such as `#eval`. The program also refuses the few things
inside a term that run code, read a file, lift a limit or wait: `run_tac`, `native_decide`, `decide +kernel`,
`include_str`, `set_option`, `open`, `sleep` and names under `Lean`, `IO` and `System`. The list is in
[Prove/Lint.lean](../Prove/Lint.lean). It is a block list, so treat a proof from a stranger as you would any program
from one.

Each proof has a limit of 400,000 heartbeats and 60 seconds (`--heartbeats`, `--seconds`), and `flow_auto` one of
20,000 (`--auto-heartbeats`). A whole `flow check` has 200 seconds for proofs (`--total-seconds`): what is left
then stays `open`, and each proof not reached says it wasn't tried. These limits stop elaboration. They don't stop
Lean's kernel, which checks the result afterwards, so a proof can still make the kernel work for a long time or use
all the memory. The program then dies, and nothing is proved. Run it with a memory limit.

## Run a flow

```bash
docker run --rm chthonios/context-flow-server:unstable run /examples/corpus-check.json corpus-check /examples/input.json
```

This runs the flow `corpus-check` on the input and prints every node it visited and where the run came to rest, as
JSON. The effect nodes answer from the examples written on them. An example whose node's `ensures` calls a provided
interface isn't used, because nothing has held it to that `ensures`: give the node's answer and the interface's in
the answers file. To give other answers, pass
`--answers /examples/answers.json`: a JSON object from a node's name to a list of `{"in", "out"}`. Every answer must
be for a node that exists, be of its types and keep its `ensures`, or the command says which one isn't and exits
with 2. It also exits with 2, and runs nothing, when the file has a fault: check it first.

The same file gives what each provided interface answers. Its name maps to a list of answers, where `in` is an
object from each parameter's name to its argument:

```json
{ "hash.sha256": [ { "in": { "data": "YWJj" }, "out": "ungWv48Bz+pBQUDeXa4iI7ADYaOWF3qctBD/YfIAFa0=" } ] }
```

An answer must be of the interface's types and keep its contract. Two answers for the same arguments must agree. A
name that is both a node and an interface is refused, because its answers could be for either. A name such as
`check-item/check-claim` is the node of that flow alone, and its answers count before those of a plain name. Where two flows
declare one name with different signatures, an answer is read by each signature it fits.

A run that needs an answer it wasn't given rests there and says which:

```json
{ "unanswered": "hash.sha256", "node": "label", "in": { "data": "YWJj" } }
```

Add an answer with that `in` under that interface's name, and run again. The run names the first call it needs, so
each run goes one call further. With no `--answers`, no interface has an answer.

A run rests in one of these ways:

| Rest | Meaning |
|---|---|
| `ended` | A node gave a case that ends the run |
| `handedOff` | The run reached a handoff node, which a person or another system takes from here |
| `waiting` | A gathering node is waiting for places to be filled |
| `unanswered` | A node that isn't a function had no answer for its input. With `node` and `in`: a provided interface had no answer for a call that node needed |
| `noEdge` | No single edge accepted an output. A `guards` obligation that is proved rules this out |
| `broken`, `outOfFuel` | Never happen in a flow that passes the check. Theorem 3 proves it |

## Step a node

```bash
docker run --rm chthonios/context-flow-server:unstable \
  step /examples/corpus-check.json check-item route-item /examples/requests/route-item-in.json
```

This runs one `function` node on one input, and prints what it gives and where the run goes:

| Field | Holds |
|---|---|
| `output` | The node's output |
| `edge` | The edge taken, or `null` when the run rests here |
| `rest` | Where the run rests, as `run` prints it, or `null` when it goes on |
| `next` | Each node that starts next: its `flow`, its `node` and its `input` |

After an `each` edge, `next` has the start node of the `via` flow once for each element. The gathering node starts
when they finish, so it is in `next` only when the list is empty. A step doesn't know how often an edge was taken
before, so whoever steps a flow counts the uses of an edge that has a `bound`.

`--answers FILE` gives what the provided interfaces answer, as for `run`. A step that needs an answer it wasn't
given rests `unanswered`, with the call to add, and `next` is empty. `output` is `null` when the transform needed
it, and the node's output when a guard or a bind did.

## Judge an output

```bash
docker run --rm chthonios/context-flow-server:unstable \
  judge /examples/corpus-check.json corpus-check summarise-check \
  /examples/requests/summarise-check-in.json /examples/requests/summarise-check-out.json
```

This says whether the output is one that the node may give for the input: it has the node's type and keeps the
node's `ensures`. It prints `{"ok": true}`, or `{"ok": false, "reason": …}`. It doesn't compare the output with a
`function` node's transform: `step` gives that.

`--answers FILE` gives what the provided interfaces answer, as for `run`. When the node's `ensures` needs an answer
it wasn't given, nothing is judged: the command exits with 2 and prints the call to add.

Both commands exit with 0 when they have an answer, and with 2 when they refuse: the file has a fault, there is no
such flow or node, or the input isn't of the node's type. `step` refuses a node that isn't a `function`, and `judge`
refuses a handoff.

## Outline a flow

```bash
docker run --rm chthonios/context-flow-server:unstable outline /examples/loan-approval.json loan-approval
```

This prints what a player needs to draw the flow and build its forms, as one JSON object: `graph`, the digest that
`flow digest` prints; `flow`, its name; and `flows`, the flow and each it runs. A field with nothing to say is left out.

| In a flow | Holds |
|---|---|
| `start` | The start node |
| `nodes` | Each node's `name` and `kind`; the JSON Schema of its `in` and `out`; its `examples`; and its `ends`, `ensures`, the edge it `gathers` and the flow it `runs` |
| `edges` | Each edge's `name`, `from`, `case` and `to`; its `bound`, `otherwise` and `via`; and its `guard`, `bind` and `each` as they were written |
| `provided` | Each provided interface it may call: the schema of its parameters as `in`, of its result as `out`, and its `ensures` |

Each schema is whole, with no `$ref`. It is never stricter than what `run` accepts, so an input it takes can still be
refused. A `format` is a hint and not a test: the language's time `13:05:00` has no offset, which JSON Schema's `time`
asks for. A record's `x-order` lists its fields in the order they were declared.

## Trace a run

```bash
docker run --rm chthonios/context-flow-server:unstable trace /examples/corpus-check.json corpus-check /examples/input.json
```

This runs the flow as [`run`](#run-a-flow) does, and prints what a person needs to watch it. No example is used as an
answer, so give each with `--answers`. Theorem 7 says that the visits and where they rest are the run's.

| Field | Holds |
|---|---|
| `graph` | The digest that `flow digest` prints |
| `visits` | What `run` prints for each visit, and the fields below |
| `rest` | What `run` prints |
| `at` | The `id` of the visit the run rests at |
| `pending` | Each answer the run waits for |

| In a visit | Holds |
|---|---|
| `id` | Its place: `0`, `1` and so on. In the flow that visit `3` runs it is `3/0`, and in the run of element 2 of the edge that visit `3` took, `3#2/0`. A new answer elsewhere doesn't change it |
| `parent`, `element` | The visit that started the flow it is in, and which element that flow is run for, from 0 |
| `guards` | Each edge that leaves on the output's case, and whether its guard `holds`: `null` when the guard needs an answer |
| `bound` | For a bounded edge, the uses `left` before this one, and whether the run went to `otherwise` |
| `to` | The next node of the same run |

| In an entry of `pending` | Holds |
|---|---|
| `key` | The name to give its answer under |
| `flow`, `node`, `visits` | What waits. Two visits that ask one question are one entry |
| `interface` | The provided interface, when that is what is asked |
| `in`, `answer` | What it is asked, and the JSON Schema of the answer |
| `examples` | The outputs of the node's examples that have this `in` |
| `given` | The output you gave, when the node's `ensures` needs a call that has no answer |
| `for` | On that call: each node whose answer waits for it |
