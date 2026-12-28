# Answer a flow's questions with a service

In the context reader's flow player, a person answers what a flow can't compute. With a `Producer` in the flow's
namespace, a service can answer instead, when the person asks it to. This folder has two `Producer`s, their Routes, and a
small service that answers the corpus check's four questions. It judges nothing: its answers are fixed.

| Producer | Its reply |
|---|---|
| `judge-now` | Comes at once, over HTTP |
| `judge-later` | Comes later. The call goes on a queue, and the reply is stored as a `FlowAnswer` |

You need Chthonios with the context pack and the flow service, as in
[Run it with the whole stack](../README.md#run-it-with-the-whole-stack).

## Try it

Run these from the root of this repository.

```sh
python3 -I tools/flow_store.py examples/corpus-check.json --namespace context-flows --apply http://127.0.0.1:18080/iac
docker compose -f deploy/calls/compose.yml up -d
deploy/calls/apply.sh http://127.0.0.1:18080/iac deploy/calls/in-process.env context-flows
```

Open `corpus-check` in the reader, choose **Play this flow**, and give it a corpus. At a question, choose a `Producer`
under **Ask a service…** and press **Ask it**. The service takes three seconds, which `CALLS_DELAY_SECONDS` changes.

| Corpus | The service says |
|---|---|
| `handbook` | One claim and one unit. Both pass |
| `draft` | Two claims and a unit. `claim-2` fails |
| `empty` | Nothing to check |
| `down` | 503 |
| `silent` | An empty reply |
| `garbled` | A reply that isn't JSON |
| Anything else | That there is no such corpus |

## Put the queues on JMS

With `in-process.env` the queues are in the server's own process, and a restart loses the calls that are waiting. With
`jms.env` they are on the JMS broker that the server is connected to, and outlive a restart. A call that the service is
answering when the server stops is lost either way, because it isn't sent twice. The player goes on waiting, and a person
can send it again.

If your server has a broker, run `apply.sh` with `jms.env`. For the whole stack, which has none, this starts one:

```sh
docker compose -f deploy/calls/compose.yml --profile jms up -d
```

Start Chthonios with `SPRING_ARTEMIS_BROKER_URL=tcp://calls-broker:61616`, then run:

```sh
deploy/calls/apply.sh http://127.0.0.1:18080/iac deploy/calls/jms.env context-flows
```

## Use your own service

A `Producer` gets what the node was given as its body, and four headers.

| Header | Holds |
|---|---|
| `x-chth-flow-call` | The call's name, and the name of its `FlowAnswer` |
| `x-chth-flow-namespace` | The namespace |
| `x-chth-flow-flow` | The flow that has the node |
| `x-chth-flow-node` | The node, or the provided interface |

The reply is the node's output as JSON, such as `{"tag": "Failed", "value": {"reason": "no such corpus"}}`. The flow
service checks it, and the player shows why when it is refused.

Copy [`routes.yaml.tmpl`](routes.yaml.tmpl) and [`producers.yaml.tmpl`](producers.yaml.tmpl), and set `CALLS_URI` to your service. To answer
later, give the `Producer` the label `flow.chthonios.org/reply: later`, and have a Route store a `FlowAnswer` with the call's
name. `calls-answer` does that by posting to `CHTHONIOS_URI`, which must be reachable from the server without signing in.

A `FlowAnswer` starts no work. It stays until someone deletes it.

## Test

```sh
python3 -I deploy/calls/e2e.py http://127.0.0.1:18080/iac context-flows
```

## Remove

```sh
docker compose -f deploy/calls/compose.yml --profile jms down
for r in calls-now calls-later calls-worker calls-answer; do
  curl -X DELETE "http://127.0.0.1:18080/iac/namespaces/flow/Route/$r?apiVersion=iac.chthonios.org/v1"
done
for p in judge-now judge-later; do
  curl -X DELETE "http://127.0.0.1:18080/iac/namespaces/context-flows/Producer/$p?apiVersion=iac.chthonios.org/v1"
done
```
