# The flow service on the demo stack

The service runs beside eval and the agents server. The Chthonios server is the only thing that calls it, and it
calls only the Chthonios server. It keeps nothing: every answer is read from what is stored.

## Before you begin

- The demo stack runs, with Chthonios on `127.0.0.1:18080`. Its Compose file is in `chthonios-context-agents-server`,
  beside this repository, and its settings are in `~/.local/share/chthonios-demo/stack.env`.
- You have `envsubst`, which is part of GNU gettext.

Run every command from the root of this repository.

## Install

```sh
# 1. The image
docker build -t chthonios/context-flow-server:local .

# 2. The flow vocabulary, whose Flow kind has the verbs
(cd ../chthonios-context && .venv/bin/python -I tools/apply.py --base http://127.0.0.1:18080/iac \
  flow/ref-schemas.yaml flow/CustomResourceDefinitions.yaml)

# 3. The container
OPENCODE_API_KEY=unused docker compose --env-file ~/.local/share/chthonios-demo/stack.env \
  -f ../chthonios-context-agents-server/deploy/compose.yml -f deploy/compose.demo.yml up -d --no-deps flow

# 4. The Routes
deploy/apply-routes.sh http://127.0.0.1:18080/iac deploy/standalone.env
```

An emit through Chthonios has been tried up to a reply of 136 KB and a wait of 80 seconds on this stack. A package of
several megabytes hasn't: the server refuses a resource over 3,145,728 characters, a number over 1,000 digits and some
characters outside the basic plane, so `examples/emitted/ops.json` can't be stored whole. A deployment whose verbs go
over JMS may also cut a reply off at 60 seconds. One emit or check runs at a time in the service, for every namespace.

A `FlowCheck` written before the service took its digest from Lean keeps its old `graph` until its flow is next
checked. Until then it differs from the `graph` of a `FlowEmit` of the same flow. The `check` verb checks one now.

Keep `--no-deps flow` in step 3. It leaves the stack's other containers alone. The agents server's Compose file asks for
`OPENCODE_API_KEY` even though this container doesn't use it, and without `--no-deps flow` the value `unused` would
reach the agents server.

A flow that was stored before the service ran has no `FlowCheck` until something in its namespace changes. Applying the
same resources again changes nothing. Ask for a check instead:

```sh
curl -X POST 'http://127.0.0.1:18080/iac/namespaces/context-flows/Flow/corpus-check/check?apiVersion=flow.chthonios.org/v1' \
  -H 'Content-Type: application/json' -d '{}'
```

## Test

```sh
deploy/e2e.sh
```

It stores the example flows in a namespace of its own, `flow-e2e`, tests the checks, the verbs and the proofs through
the Chthonios server, and deletes the namespace. It stores good proofs, wrong ones and ones that cheat, and changes a
flow under a good proof. It stores the order, whose types are the scalars and a map, and runs it. It takes about two minutes and exits 1 at the first thing that differs.

## The Routes

| Route | From | To |
|---|---|---|
| `flow-events-topic` | The resource event topic | A queue. It passes writes of a `Flow`, `Node`, `Edge` or `Proof`, and of a Statement whose text refers to a `Flow` |
| `flow-events-forward` | The queue | `POST /events` on the service |
| `flow-verbs` | `direct:flow-verbs`, where the `Flow` kind's advice sends `check`, `step`, `run` and `judge` | `POST /verbs` on the service |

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
docker rm -f chthonios-agents-flow-1
for r in flow-events-topic flow-events-forward flow-verbs; do
  curl -X DELETE "http://127.0.0.1:18080/iac/namespaces/flow/Route/$r?apiVersion=iac.chthonios.org/v1"
done
```

The five verbs then fail with a 500. Everything else about a flow still works.
