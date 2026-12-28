# The flow service

The service checks, runs and emits flows that are stored in Chthonios. It holds no meaning of its own: it asks the Lean program.

- [Check flows stored in Chthonios](#check-flows-stored-in-chthonios)
- [The service](#the-service)

## Check flows stored in Chthonios

A flow is stored in a Chthonios server as `Flow`, `Node` and `Edge` resources of `flow.chthonios.org/v1`. Where each
edge leaves and arrives is said by two Statements, `flow:from` and `flow:to`, with the Flow as their context. The
context pack's [`flow` vocabulary](https://github.com/craigparra/chthonios-context/blob/main/flow/index.md) defines the kinds, and its schema refuses a
malformed resource when it is written.

```sh
tools/check-stored.sh http://127.0.0.1:18080/iac context-flows
```

The script reads the namespace, turns the resources into the file `flow check` reads, and checks it. It takes the
same options as `flow check`, after the namespace. It exits as `flow check` does, and with 3 when the stored graph
can't be read or is malformed: an edge has no `flow:to` Statement, a resource has a field that isn't one, or the
namespace holds no flows. It exits with 64 when it is called wrongly, and with Docker's own code, such as 125, when
the image is missing.

[`tools/flow_resources.py`](../tools/flow_resources.py) is the exporter's command. The exporter itself is in the service's
package, [`resources.py`](../service/flow_service/resources.py). It also reads a file:

```sh
python3 -m venv .venv && .venv/bin/pip install pyyaml
.venv/bin/python -I tools/flow_resources.py --file ../chthonios-context-praxes/corpus/flows.yaml > /tmp/corpus-flows.json
docker run --rm -v /tmp:/work chthonios/context-flow-server:unstable check /work/corpus-flows.json
```

The exporter only reshapes. It copies every text field as it is and never reads the flow language. It lists nodes and
edges by name, because a stored graph has no order of its own. `--flow NAME` exports that flow and every stored flow
it runs.

[`tools/flow_store.py`](../tools/flow_store.py) goes the other way. It stores a flow file, and its proofs, in a namespace:

```sh
python3 -I tools/flow_store.py examples/fading-echo.json --namespace context-flows-echo \
  --proofs examples/fading-echo.proofs.json --apply http://127.0.0.1:18080/iac
```

Without `--apply` it prints the resources. The flows of a namespace share its names, so a node that two flows name must
be the same in both. `tools/flow_resources.py --proofs` prints the stored proofs as the file `flow check --proofs` reads.

The corpus praxis stores the corpus check this way, in `corpus/flows.yaml`. A test holds it equal to
[`examples/corpus-check.json`](../examples/corpus-check.json), so change the two together:

```sh
.venv/bin/python -I -m unittest discover -s tools -p 'test_*.py'
```

## The service

The service runs beside a Chthonios server and is called only by it. [deploy/README.md](../deploy/README.md) says how to
install it.

**It checks a flow when the flow or a proof of it changes.** Two seconds after the last write to a flow's resources,
Statements or `Proof`s, it checks every flow in that namespace and writes a `FlowCheck` named `<flow>-check` beside each. It writes one only when the
result differs from the stored one, and deletes the `FlowCheck` of a flow that is gone.

| Field of a `FlowCheck` | Holds |
|---|---|
| `status` | `sound`, `open` or `unsound`, as [above](commands.md#check-a-flow) |
| `graph` | The digest of the flow and the flows it runs, as exported: what `flow digest` prints, and what an emit of the same graph records. It is absent when they can't be exported |
| `faults` | Each fault's `subject` and `message`. A graph that can't be exported or loaded has one, whose subject is the flow. So has a check that didn't finish, because the program died or ran out of time: its `status` is `open`, and it has no obligations |
| `obligations`, `unreached` | What `flow check --json` prints. Each obligation has its statement in Lean, how it was proved, and why each stored proof of it failed. One that calls a provided interface has `assumes`: each contract its proof may use, as `interface` and `ensures` |
| `checks`, `computedBy` | The `Flow`, and the service's version with the time |

**A proof is a `Proof` resource in the flow's namespace.** It names the `Flow` it `proves`, the `obligation` by its id,
and the tactics in `lean`. Nothing is stored about whether it holds. At every check the service gives the program the
flow as it is now and the proofs stored for it, and the program checks each [as `flow prove` does](commands.md#what-makes-a-proof-count).
So a proof counts only while it proves the flow as stored: change the flow and the same `Proof` may stop counting, and
the `FlowCheck` says so. A proof that fails is listed under its obligation's `attempts` with the reason, and the
obligation stays open. A proof of an obligation that is already settled, or of one the flow doesn't have, is ignored,
and the service's log names it.

```sh
echo_ns='http://127.0.0.1:18080/iac/namespaces/context-flows-echo'
curl -s "$echo_ns/Proof?apiVersion=flow.chthonios.org/v1" | python3 -m json.tool | grep '"name"'
curl -s "$echo_ns/FlowCheck/echo-words-check?apiVersion=flow.chthonios.org/v1" | python3 -m json.tool
curl -s "$echo_ns/FlowCheck/echo-text-check?apiVersion=flow.chthonios.org/v1" | python3 -m json.tool
```

**It answers seven verbs on a stored `Flow`,** each through the Chthonios server:

```sh
flows=http://127.0.0.1:18080/iac/namespaces/context-flows/Flow
ask() { curl -s -X POST "$flows/$1/$2?apiVersion=flow.chthonios.org/v1" -H 'Content-Type: application/json' -d "$3"; }

ask corpus-check check '{}'
ask check-item step '{"node": "route-item", "input": {"tag": "Claim", "value": {"id": "claim-1"}}}'
ask corpus-check run '{"input": {"corpus": "handbook"}}'
ask corpus-check judge '{"node": "summarise-check", "input": {"name": "c1-final"}, "output": {"tag": "Summary", "value": {"passed": 2, "failed": 0}}}'
ask corpus-check emit '{"binding": "corpus-check-python"}'
ask corpus-check outline '{}'
ask corpus-check trace '{"input": {"corpus": "handbook"}}'
```

| Verb | Replies |
|---|---|
| `check` | The `FlowCheck`, checked now. It repairs a lost event |
| `step` | What [`flow step`](commands.md#step-a-node) prints. `answers` in the body does what `--answers` does |
| `run` | What [`flow run`](commands.md#run-a-flow) prints. `answers` in the body does what `--answers` does |
| `judge` | What [`flow judge`](commands.md#judge-an-output) prints. `answers` in the body does what `--answers` does |
| `emit` | What [`flow emit`](emit.md) prints without `--out`, and `record`, the name of the `FlowEmit` it kept. `binding` in the body is the name of a stored `Binding` in the flow's namespace. `allowOpen` does what `--allow-open` does |
| `outline` | What [`flow outline`](commands.md#outline-a-flow) prints |
| `trace` | What [`flow trace`](commands.md#trace-a-run) prints. `answers` in the body does what `--answers` does |

A verb is refused with a 400 and the reason when its body doesn't fit the verb's schema, when the flow has a fault, or when
the program refuses the request. A flow that isn't stored is a 404, and an `emit` that names a binding that isn't stored is a 400 that names it.

**A binding is stored beside its flow.** A `Binding` names its `Flow`, a `Profile` and the package, and both refer to
`Direction`s, as [the binding vocabularies](https://github.com/craigparra/chthonios-context/blob/main/flow-bind/index.md) say. For an emit the service reads
the `Binding`, the `Profile` it names, in the namespace the reference gives or the binding's own, and each `Direction`
from its vocabulary's namespace. It writes them as [the exported binding](emit.md#the-binding) and gives that to the program.
It resolves references and copies fields, and decides nothing: a direction that was changed on the server is exported
as it is stored, and the program refuses it if it no longer fits. A `Profile` or a `Direction` that isn't there is a
400 that names it. A binding's `interfaces` are copied too: each operation's `Flow` reference becomes the flow's
name, and its `content`, `plain`, `fails` and `quiet` are copied as they are stored. An interface or an operation with
a field the exporter doesn't copy is a 400 that names it. `service/flow_service/resources.py` has `binding_resources` and `direction_resources`, which write
an exported binding as the resources that store it.

**It keeps a record of each emit, and no files.** An emit passes the flow, the stored proofs of every flow in the
package, and the exported binding to the program, which checks the flow before it emits. The service writes a
`FlowEmit` named as the binding, in small letters, and replies with the files. The record holds a reference to the
binding, the `bindingDigest`, the `package`, the `graph`, the `output`, the `generator` and the `verdict`, each as the
program printed it. The service writes the record only when it differs from the stored one, and a refused emit keeps
none. A check of the namespace deletes the `FlowEmit` of a flow or a binding that is gone. The record's fields are in
[the vocabulary's page](https://github.com/craigparra/chthonios-context/blob/main/flow/index.md).

**It answers one verb on a stored `Binding`,** `check`:

```sh
curl -s -X POST 'http://127.0.0.1:18080/iac/namespaces/context-flows-echo/Binding/echo-python/check?apiVersion=flow-bind.chthonios.org/v1' \
  -H 'Content-Type: application/json' -d '{}'
```

It runs the emit and keeps neither the files nor a record. The reply is a 200 whether or not the binding can be
emitted:

| Field | Holds |
|---|---|
| `emits` | Whether the flow can be emitted with the binding as it stands. `allowOpen` in the body allows an open flow |
| `reasons` | Why not: what the program said, or the `Profile`, `Direction` or `Flow` that isn't there |
| `flow`, `record` | The flow the binding is of, and the name of the binding's `FlowEmit` |
| `bindingDigest`, `graph`, `output`, `generator`, `verdict` | What an emit would record now. They are absent when it can't be emitted |
| `current` | Whether the stored `FlowEmit` has that `graph`, `bindingDigest`, `output` and `generator` |

A write of a `Binding`, a `Profile` or a `Direction` starts no work: no Route passes one to the service. So `current`
is computed when it is asked for, and a profile that names a direction the generator lacks is found by `check`.

| To know | Do |
|---|---|
| Whether an emit is still what the flow and the binding give | Ask the `Binding` to `check`, and read `current` |
| Whether the flow has changed since it was emitted | Compare the `FlowEmit`'s `graph` with the `FlowCheck`'s `graph` |
| Whether a folder is that emit | Compare the SHA-256 of the folder's `flow-manifest.json` with the `FlowEmit`'s `output` |

[`chth-ctx flow emit`](https://github.com/craigparra/chthonios-context-agents/blob/main/docs/flow.md), in the toolkit, calls the verb and writes the folder:

```sh
chth-ctx flow emit echo-text --namespace context-flows-echo --binding echo-python \
  --base http://127.0.0.1:18080/iac --out /tmp/echo
```
