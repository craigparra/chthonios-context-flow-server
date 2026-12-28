# Run the flow service beside Chthonios

The service checks, runs and emits flows stored in Chthonios. Only the Chthonios server calls it, and it calls only the
Chthonios server. It keeps nothing: every answer is read from what is stored.

- [Run it with the whole stack](#run-it-with-the-whole-stack)
- [Add it to a Chthonios of your own](#add-it-to-a-chthonios-of-your-own)
- [Store and emit a flow](#store-and-emit-a-flow)
- [Deliver flows](#deliver-flows)
- [Have a model write a body](#have-a-model-write-a-body)
- [Answer a flow's questions with a service](#answer-a-flows-questions-with-a-service)
- [Run your own build](#run-your-own-build)
- [Test](#test)
- [The Routes](#the-routes)
- [Settings](#settings)
- [Remove](#remove)

## Run it with the whole stack

The agent server's Compose stack includes this service.
[Run the whole stack](https://github.com/craigparra/chthonios-context-agents-server/blob/main/deploy/README.md) starts it,
with Chthonios on `127.0.0.1:18080`, and connects it. The rest of this page uses that address.

## Add it to a Chthonios of your own

You need the context pack on the server, which brings the kinds for flows and bindings.

1. Run the image on the network that Chthonios is on. **Publish no port.**

   ```sh
   docker run -d --name flow --network context --memory 4g -e CHTHONIOS_BASE=http://chthonios:8080/iac --entrypoint uvicorn \
     chthonios/context-flow-server:unstable flow_service.app:build --factory --host 0.0.0.0 --port 8000 --no-access-log
   ```

2. Create its Routes. [`standalone.env`](standalone.env) names the event topic, a queue and the service's address: copy and
   change it if yours differ.

   ```sh
   deploy/apply-routes.sh http://127.0.0.1:18080/iac deploy/standalone.env
   ```

## Store and emit a flow

**Store a binding beside its flow.** An emit names a stored `Binding`. `tools/flow_store.py --binding` writes one, with
its `Profile`, from an exported binding:

```sh
python3 -I tools/flow_store.py examples/fading-echo.json --namespace context-flows-echo \
  --proofs examples/fading-echo.proofs.json --binding examples/bindings/fading-echo.json --apply http://127.0.0.1:18080/iac
python3 -I tools/flow_store.py examples/zones.json --namespace context-flows-zones \
  --binding examples/bindings/zones.json --binding examples/bindings/zones-later.json --apply http://127.0.0.1:18080/iac
```

`deploy/change-profile.sh BINDING PROFILE [namespace] [base]` gives a stored binding another profile. Nothing is
emitted when a binding changes: ask the binding to `check`, and emit again.

A `FlowEmit` of the shape before bindings were stored, named `<flow>-<package>`, no longer fits its kind. Delete it, or
let the next check of its namespace delete it.

An emit through Chthonios has been tried up to a reply of 136 KB and a wait of 80 seconds on this stack. A package of
several megabytes hasn't: the server refuses a resource over 3,145,728 characters, a number over 1,000 digits and some
characters outside the basic plane, so `examples/emitted/ops.json` can't be stored whole. A deployment whose verbs go
over JMS may also cut a reply off at 60 seconds. One emit or check runs at a time in the service, for every namespace.

A `FlowCheck` written before the service took its digest from Lean keeps its old `graph` until its flow is next
checked. Until then it differs from the `graph` of a `FlowEmit` of the same flow. The `check` verb checks one now.

A flow that was stored before the service ran has no `FlowCheck` until something in its namespace changes. Applying the
same resources again changes nothing. Ask for a check instead:

```sh
curl -X POST 'http://127.0.0.1:18080/iac/namespaces/context-flows/Flow/corpus-check/check?apiVersion=flow.chthonios.org/v1' \
  -H 'Content-Type: application/json' -d '{}'
```

## Deliver flows

The agent server delivers a flow's package when a request asks for the task `deliver-flow`: it commits the package on
the binding's own branch and pushes it. No model is called. The whole stack has a git repository for this, in its volume
`deliver`, at `/deliver/flows.git`. To deliver somewhere else, see the agent server's
[settings](https://github.com/craigparra/chthonios-context-agents-server/blob/main/docs/container.md#deliver-flows-with-git).

Install the praxis, which is one route. Run this from `chthonios-context-praxes`.

```sh
chth-ctx praxis install delivery --base http://127.0.0.1:18080/iac
```

Ask the Secretary to deliver a binding, such as `echo-python` in `context-flows-echo`. Then read its branch, or copy
the repository out and clone from the copy:

```sh
docker exec chthonios-agents-agents-1 git --git-dir /deliver/flows.git log --oneline flow/context-flows-echo/echo-python
rm -rf /tmp/flows.git /tmp/echo
docker cp chthonios-agents-agents-1:/deliver/flows.git /tmp/flows.git
git clone --branch flow/context-flows-echo/echo-python /tmp/flows.git /tmp/echo
```

A delivery writes a `FlowDelivery` beside the flow, with the branch and the commit. No Route passes one to the flow
service or to the agent server, so the write starts nothing.

## Have a model write a body

The praxis `bodies` has a model write a node's body several times over. The agent server judges each candidate with the
package's own examples, and the best goes on the binding's branch. The toolkit's
[flow page](https://github.com/craigparra/chthonios-context-agents/blob/main/docs/flow.md#have-a-model-write-a-body) says how it chooses. It needs what
delivery needs, and these, from the root of this repository with the other repositories beside it:

```sh
# 1. The languages' tools, over the agent server's image. Then start its container again with AGENTS_TAG=judge.
../chthonios-context-agents-server/judge/build.sh chthonios/context-agents-server:unstable chthonios/context-agents-server:judge py js

# 2. The praxis: publish its persona and skill, release the versions it prints, and install it
cd ../chthonios-context-praxes
tools/publish.sh bodies --base http://127.0.0.1:18080/iac
chth-ctx kit release VERSION --reason "Reviewed" --base http://127.0.0.1:18080/iac    # once for each
chth-ctx praxis install bodies --base http://127.0.0.1:18080/iac
cd -

# 3. A flow whose binding names examples, with what the body must do in words
python3 -I tools/flow_store.py examples/corpus-check.json --namespace context-flows --binding examples/bindings/corpus-check.json \
  --describe check-claim-examples=examples/examples/check-claim.txt --apply http://127.0.0.1:18080/iac
```

Then ask the Secretary: "write a body for `check-claim` with the binding `corpus-check-python`". That is three model calls.

**A body runs in the agent server's container, as its user.** What a writer is told forbids files, connections and
processes, and nothing makes them impossible.

## Answer a flow's questions with a service

In the context reader's flow player, a service can answer what a flow can't compute, at once or later.
[`calls/`](calls/README.md) has an example with its Routes, in process or over JMS.

## Run your own build

Build the image, then start only this service with it. `stack.env` holds your stack's settings.

```sh
docker build -t chthonios/context-flow-server:local .
FLOW_TAG=local docker compose --env-file stack.env -f ../chthonios-context-agents-server/deploy/compose.yml up -d --no-deps flow
```

Keep `--no-deps flow`: it leaves the other containers alone.

## Test

```sh
deploy/e2e.sh
```

It stores the example flows in a namespace of its own, `flow-e2e`, tests the checks, the verbs and the proofs through
the Chthonios server, and deletes the namespace. It stores good proofs, wrong ones and ones that cheat, and changes a
flow under a good proof. It stores the order, whose types are the scalars and a map, and runs it. It stores bindings, emits by their names, checks that a binding to a language with no emitter is refused by name and that the server refuses a profile of it that isn't its own, changes one and emits again, and makes a direction of its own in the namespace `flow-bind-e2e`, which it also deletes. It runs the echo's command and calls its API from the emitted folder, checks that an API without its direction and one with a flow twice are refused, and checks that a command without its direction, one of two operations and a quiet handoff that is no handoff are each refused. When the agent server is set up to deliver, it asks for the echo's delivery with requests, as the Secretary does, and checks the branch, the record and the failures. It reads the repository inside the agent server's container, and removes its own branch and requests. When the agent server has the tools for Python, it writes three candidates' results by hand, asks for the choice between them, and checks that the right one is on the binding's branch and that asking again changes nothing. No model is called. Otherwise it prints `skipped: delivery` or `skipped: the choice of a body`. It takes about five minutes and exits 1 at the first thing that differs.

## The Routes

| Route | From | To |
|---|---|---|
| `flow-events-topic` | The resource event topic | A queue. It passes writes of a `Flow`, `Node`, `Edge` or `Proof`, and of a Statement whose text refers to a `Flow` |
| `flow-events-forward` | The queue | `POST /events` on the service |
| `flow-verbs` | `direct:flow-verbs`, where the `Flow` kind's advice sends `check`, `step`, `run`, `judge`, `emit`, `outline` and `trace`, and the `Binding` kind's its `check` | `POST /verbs` on the service |

- A `FlowCheck` never passes, so the service doesn't hear its own writes.
- Each Route removes the headers that say who called.
- Delivery is best effort. The `check` verb repairs a lost event.
- Change a Route with `apply-routes.sh`, which deletes and creates. An update holds up the event topic for 45 seconds.

[`routes.yaml.tmpl`](routes.yaml.tmpl) is the template, and `render.sh` fills it from an env file.
`.venv/bin/python -I deploy/test_render.py` tests the result.

The container has 4 GB of memory. A stored proof can make Lean's kernel ask for more. The check then dies, and the
`FlowCheck` says that it didn't finish.

## Settings

| Variable | Default | Sets |
|---|---|---|
| `CHTHONIOS_BASE` | `http://chthonios:8080/iac` | The Chthonios server |
| `FLOW_DEBOUNCE_SECONDS` | `2` | How long a namespace must be quiet before it is checked |
| `FLOW_BOUND` | The program's, 3 | How large the values a check tries are |
| `FLOW_LOG_LEVEL` | `INFO` | How much is logged |

## Remove

```sh
docker rm -f chthonios-agents-flow-1    # or the name you gave it
for r in flow-events-topic flow-events-forward flow-verbs; do
  curl -X DELETE "http://127.0.0.1:18080/iac/namespaces/flow/Route/$r?apiVersion=iac.chthonios.org/v1"
done
```

The seven verbs then fail with a 500. Everything else about a flow still works.
