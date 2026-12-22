# chthonios-context-flow-server

The flow language and its checker, for [Proved Flows](../chthonios-session-work/docs/superpowers/specs/2026-12-22-proved-flows-design.md).
A flow is a program written as a graph: each node is a function with a strict input and output, and each edge is a
rule that says when to go on. This repository defines what a flow means, in Lean 4, and checks one.

It holds two things:

- **The Lean program `flow`,** which checks, runs, steps and judges flows in a file. It is the only thing that reads the
  flow language.
- **The flow service,** in `service/`, which does the same for flows stored in Chthonios. See [The service](#the-service).

## Build and run

You need Docker. Lean itself isn't needed on your machine.

```bash
docker build -t chthonios/context-flow-server:local .
docker run --rm chthonios/context-flow-server:local
```

The build compiles the program, runs its tests, checks that no theorem leans on an unproved step, and runs the
service's tests against the program. It stops if any of these fails. The second command prints the usage.

## Check a flow

```bash
docker run --rm chthonios/context-flow-server:local check /examples/corpus-check.json
```

The image carries the example, [examples/corpus-check.json](examples/corpus-check.json): the corpus check written as
two flows. The command prints, for each flow in the file:

```text
flow check-item: open
  open     ensures route-item: for every in, with out the transform's output: out == in
           6 tried, none failed

flow corpus-check: open
  open     gather check-completion: for every in where no place of in.results is none: the output isn't Wait
           7014 tried, none failed; the search was cut short
  open     guards summarise-check: for every out of case Summary: exactly one of (0 < out.passed + out.failed), (out.passed + out.failed <= 0)
           147 tried, none failed
```

A flow is one of three things:

| Status | Meaning |
|---|---|
| `unsound` | The structure has a fault, or an obligation has a counterexample. Don't run it |
| `open` | The structure is right, and the theorems below hold of it. Some obligation is neither proved nor refuted |
| `sound` | The structure is right and every obligation is proved |

The lines under a flow are:

- **`fault`**: something the structure gets wrong, such as a bind of the wrong type or a cycle with no bound.
- **`refuted`**: an obligation with a counterexample, printed as the node's input and output.
- **`open`**: an obligation that held for every value tried. The line says how many, and whether the search stopped
  at its cap of 10,000.
- **`proved`**: an obligation whose type has finitely many values, all of which were tried.
- **`note`**: a node that can't be reached from the start.

There are three kinds of obligation:

| Kind | What must hold |
|---|---|
| `guards` | Every output of a case is accepted by exactly one of the edges that leave on it |
| `gather` | A gathering node doesn't answer `Wait` once every place is filled |
| `ensures` | A function node's transform keeps the node's `ensures` |

The search trusts two things it can't check. An `effect` or `relation` node may give any output of its type that
meets its `ensures`: [`judge`](#judge-an-output) is what holds real code to that. And a `flow` node
may give any output of its type, so it takes no `ensures` of its own.

`--bound N` sets how large the values tried are, and defaults to 3. `--json` prints the same as JSON. The command
exits with 0, with 1 if any flow is unsound, and with 2 if the file can't be read.

To see a refutation, check one of the broken flows in [examples/broken/](examples/broken/):

```bash
docker run --rm chthonios/context-flow-server:local check /examples/broken/guards-gap.json
```

To check a file of your own, mount its folder:

```bash
docker run --rm -v "$PWD:/work" chthonios/context-flow-server:local check /work/my-flow.json
```

## Run a flow

```bash
docker run --rm chthonios/context-flow-server:local run /examples/corpus-check.json corpus-check /examples/input.json
```

This runs the flow `corpus-check` on the input and prints every node it visited and where the run came to rest, as
JSON. The effect nodes answer from the examples written on them. To give other answers, pass
`--answers /examples/answers.json`: a JSON object from a node's name to a list of `{"in", "out"}`. Every answer must
be for a node that exists, be of its types and keep its `ensures`, or the command says which one isn't and exits
with 2. It also exits with 2, and runs nothing, when the file has a fault: check it first.

A run rests in one of these ways:

| Rest | Meaning |
|---|---|
| `ended` | A node gave a case that ends the run |
| `handedOff` | The run reached a handoff node, which a person or another system takes from here |
| `waiting` | A gathering node is waiting for places to be filled |
| `unanswered` | A node that isn't a function had no answer for its input |
| `noEdge` | No single edge accepted an output. A `guards` obligation that is proved rules this out |
| `broken`, `outOfFuel` | Never happen in a flow that passes the check. Theorem 3 proves it |

## Step a node

```bash
docker run --rm chthonios/context-flow-server:local \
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

## Judge an output

```bash
docker run --rm chthonios/context-flow-server:local \
  judge /examples/corpus-check.json corpus-check summarise-check \
  /examples/requests/summarise-check-in.json /examples/requests/summarise-check-out.json
```

This says whether the output is one that the node may give for the input: it has the node's type and keeps the
node's `ensures`. It prints `{"ok": true}`, or `{"ok": false, "reason": …}`. It doesn't compare the output with a
`function` node's transform: `step` gives that.

Both commands exit with 0 when they have an answer, and with 2 when they refuse: the file has a fault, there is no
such flow or node, or the input isn't of the node's type. `step` refuses a node that isn't a `function`, and `judge`
refuses a handoff.

## Check flows stored in Chthonios

A flow is stored in a Chthonios server as `Flow`, `Node` and `Edge` resources of `flow.chthonios.org/v1`. Where each
edge leaves and arrives is said by two Statements, `flow:from` and `flow:to`, with the Flow as their context. The
context pack's [`flow` vocabulary](../chthonios-context/flow/index.md) defines the kinds, and its schema refuses a
malformed resource when it is written.

```sh
tools/check-stored.sh http://127.0.0.1:18080/iac context-flows
```

The script reads the namespace, turns the resources into the file `flow check` reads, and checks it. It takes the
same options as `flow check`, after the namespace. It exits as `flow check` does, and with 3 when the stored graph
can't be read or is malformed: an edge has no `flow:to` Statement, a resource has a field that isn't one, or the
namespace holds no flows. It exits with 64 when it is called wrongly, and with Docker's own code, such as 125, when
the image is missing.

[`tools/flow_resources.py`](tools/flow_resources.py) is the exporter's command. The exporter itself is in the service's
package, [`resources.py`](service/flow_service/resources.py). It also reads a file:

```sh
python3 -m venv .venv && .venv/bin/pip install pyyaml
.venv/bin/python -I tools/flow_resources.py --file ../chthonios-context-praxes/corpus/flows.yaml > /tmp/corpus-flows.json
docker run --rm -v /tmp:/work chthonios/context-flow-server:local check /work/corpus-flows.json
```

The exporter only reshapes. It copies every text field as it is and never reads the flow language. It lists nodes and
edges by name, because a stored graph has no order of its own. `--flow NAME` exports that flow and every stored flow
it runs.

The corpus praxis stores the corpus check this way, in `corpus/flows.yaml`. A test holds it equal to
[`examples/corpus-check.json`](examples/corpus-check.json), so change the two together:

```sh
.venv/bin/python -I -m unittest discover -s tools -p 'test_*.py'
```

## The service

The service runs beside a Chthonios server and is called only by it. [deploy/README.md](deploy/README.md) says how to
install it on the demo stack.

**It checks a flow when the flow changes.** Two seconds after the last write to a flow's resources or Statements, it
checks every flow in that namespace and writes a `FlowCheck` named `<flow>-check` beside each. It writes one only when the
result differs from the stored one, and deletes the `FlowCheck` of a flow that is gone.

| Field of a `FlowCheck` | Holds |
|---|---|
| `status` | `sound`, `open` or `unsound`, as [above](#check-a-flow) |
| `graph` | The SHA-256 of the flow and the flows it runs, as exported. It is absent when they can't be exported |
| `faults` | Each fault's `subject` and `message`. A graph that can't be exported or loaded has one, whose subject is the flow |
| `obligations`, `unreached` | What `flow check --json` prints |
| `checks`, `computedBy` | The `Flow`, and the service's version with the time |

**It answers four verbs on a stored `Flow`,** each through the Chthonios server:

```sh
flows=http://127.0.0.1:18080/iac/namespaces/context-flows/Flow
ask() { curl -s -X POST "$flows/$1/$2?apiVersion=flow.chthonios.org/v1" -H 'Content-Type: application/json' -d "$3"; }

ask corpus-check check '{}'
ask check-item step '{"node": "route-item", "input": {"tag": "Claim", "value": {"id": "claim-1"}}}'
ask corpus-check run '{"input": {"corpus": "handbook"}}'
ask corpus-check judge '{"node": "summarise-check", "input": {"name": "c1-final"}, "output": {"tag": "Summary", "value": {"passed": 2, "failed": 0}}}'
```

| Verb | Replies |
|---|---|
| `check` | The `FlowCheck`, checked now. It repairs a lost event |
| `step` | What [`flow step`](#step-a-node) prints |
| `run` | What [`flow run`](#run-a-flow) prints. `answers` in the body does what `--answers` does |
| `judge` | What [`flow judge`](#judge-an-output) prints |

A verb is refused with a 400 and the reason when its body doesn't fit the verb's schema, when the flow has a fault, or when
the program refuses the request. A flow that isn't stored is a 404.

## The theorems

Lean proves four things about the language, once, for every flow. They are in [Flow/Theorems/](Flow/Theorems/).
`./audit.sh` checks that none of them depends on an unproved step.

1. **A well-typed expression always gives a value of its type.** `eval_sound`: if `typeOf ctx expect e = .ok t` and
   the environment has the types `ctx` says, then `eval env e = some v` for some `v` with `HasType v t`.
   `hasType_iff` says that the checker's test for "this value has this type" is exactly `HasType`.
2. **Every case goes somewhere, and every bind fits.** `checked_cases`: in a checked file, each case of each node
   either ends the run or has an edge. `checked_bind`: on a plain edge, `bind` gives a value of the next node's input
   type, whatever well-typed output and input it is given.
3. **A checked flow comes to rest.** `exec_rests`: in a checked file, a flow run from its start on an input of its
   type, with answers of the right types, and with the fuel `fuel flows f`, never rests at `outOfFuel` and never
   rests at `broken`. The proof also shows that a run that ends carries a value of the type the flow declares.
4. **The order of the branches doesn't matter.** `exec_places`: at an `each` edge, when the branches gather, each
   place holds what its own element's run gave, in the elements' order. No place depends on another element or on
   when its run finished. `exec_order`: for the same elements in another order, the branches gather exactly when
   they did before, and the places are the same places reordered.

"Checked" means that `faultsOf` finds no fault in any flow of the file, which is what `flow check` reports.

Two limits are worth knowing:

- Theorem 3 doesn't rule out `noEdge`. Whether exactly one guard accepts each output depends on what the guards say,
  so it is a `guards` obligation for each flow, not a theorem about all flows.
- Theorem 4 is about the places, not the whole run. The gathering node sees the places in order, so a transform that
  depends on that order can give a different answer. None of the list operations lets it reorder, but `fold` can
  tell orders apart.
- Theorem 4 holds because a node's answer depends only on its input. An effect whose answer depends on what ran
  before it, or on when, is outside what the language describes.
- Theorem 3's proof shows that a run that ends carries a value of the type the flow declares, but the statement of
  `exec_rests` doesn't say so.

## Work on it

`./dev.sh` runs a command in the build container with this folder mounted, and keeps the build cache between runs:

```bash
./dev.sh lake test
```

The service's tests run without Lean, apart from those that call the program, which run when the image is built:

```bash
python3.12 -m venv service/.venv && service/.venv/bin/pip install -e 'service[test]'
(cd service && .venv/bin/pytest)
```

Some of them use answers recorded from the program, in `service/tests/data/checks.json`. The image's build fails when
the program no longer gives them. After a change to what `flow check` prints, record them again with
`service/tests/record.py`:

```bash
docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/repo" -w /repo/service --entrypoint python \
  chthonios/context-flow-server:local tests/record.py
```

That needs an image with the changed program. Build one that skips the service's tests with
`docker build --target service -t chthonios/context-flow-server:local .`

To use Lean directly, install [elan](https://github.com/leanprover/elan). It reads `lean-toolchain` and fetches the
right version, which is Lean 4.37.1.

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
lake test
```

## Decisions

Recorded as they are made.

- The program depends on Lean's own library and nothing else.
- The types and values are mutual inductive types with their own list types, because Lean can't derive equality for
  a type nested inside `List`.
- A case of a union always carries a value. A bare case such as `Passed` carries the empty record.
- `T?` is the union of `none` and `some`. In JSON it is `null` or the value, and an absent field reads as `none`.
- A union value in JSON is `{"tag": "Judged", "value": {…}}`.
- `and`, `or`, `all` and `any` evaluate every part. Nothing in the language can fail, so it makes no difference.
- An `each` edge runs a separate flow, named by `via`, once for each element, and goes to its gathering node. Each
  place holds what that flow ended with, or `none` if it rested another way. The branches aren't a region of the
  same graph, as the design first had it. This is what makes theorem 4 simple and true.
- A cycle must contain an edge with a `bound` and an `otherwise`. The bound counts uses on one path of a run.
- The checker works out a rank for each node and each flow and then verifies it edge by edge, so the proof of
  theorem 3 needs only the verification, not the way the ranks were found.
- The checker's conditions are Boolean functions, and a fault is reported whenever one is false, even if no
  detailed message covers it. So "no faults" gives the proofs everything the conditions say.
- An obligation is `proved` in this step only by trying every value of a finite type. Step 4 of the design adds
  proofs for the rest.
- For a node that isn't a function, the search tries every output of the node's type that meets its `ensures`.
- A field the loader doesn't know is refused, so a misspelt `ensures` can't silently drop a promise.
- An example on a node must keep the node's `ensures`. One that doesn't is a fault.
- A `flow` node takes no `ensures`. What it gives is what its flow ends with, and nothing would check the promise.
- `flow step` is the step that `run` takes, with nothing after it. After an `each` edge over an empty list, the
  gathering node is next.
- `flow run` refuses a file with faults, because the theorems say nothing about one.
