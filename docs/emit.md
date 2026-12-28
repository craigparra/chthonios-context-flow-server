# Emit a flow as software

`flow emit` writes a checked flow as a package, with its tests. This page describes Python's. The others differ as
[JavaScript](emit-js.md), [Java](emit-java.md) and [Rust](emit-rs.md) say.

```bash
docker run --rm -v "$PWD:/w" chthonios/context-flow-server:unstable \
  emit /examples/fading-echo.json echo-text --proofs /examples/fading-echo.proofs.json \
  --binding /examples/bindings/fading-echo.json --out /w/out/fading-echo
cd out/fading-echo && python3.12 -m unittest discover -s tests
```

This writes the flow, and every flow it runs, as a Python library, and prints how many files it wrote, left
unchanged, removed and kept. Run it again and it writes nothing: the same flow file, binding and generator version
give the same bytes.

| File | Holds |
|---|---|
| `src/<package>/types.py` | A class or an alias for each type |
| `src/<package>/<flow>.py` | A function for each `function` node, and `run`, which follows the graph and returns how the run rests |
| `src/<package>/bodies/<flow>/<node>.py` | The body of an `effect` or `relation` node. It is made once, and it is yours |
| `src/<package>/provided.py` | `Provided` and `Standard`, when a flow calls a [provided interface](language.md#provided-interfaces) |
| `src/<package>/_exports.py` | The names [the binding](#the-binding) exports, when it exports any |
| `src/<package>/cli.py` | A function for each command [the binding](#an-interface) has, when it has any. Each is a script in `pyproject.toml` |
| `tests/fixtures/cli/<command>.json`, `tests/test_cli.py` | For each run fixture of the command's flow: the arguments and standard input it is given, the exit code, and what it writes |
| `src/<package>/openapi.json` | The OpenAPI 3.1 description of the API [the binding](#an-api) has, when it has one. The generator writes it from the flow's types, and the application serves it |
| `src/<package>/api.py`, `src/<package>/api_models.py` | The FastAPI application, with a route for each operation, and Pydantic models of what it reads |
| `tests/fixtures/api/<package>.json`, `tests/test_api.py` | For each run fixture of each operation's flow: what is sent, as JSON and as plain text, and the status and body that come back. Skipped where FastAPI isn't installed |
| `src/<package>/codec.py` | Each type from and to the JSON that `flow run` reads and prints |
| `src/<package>/_runtime.py` | The rests, and the scalar classes and operations this package uses and no others |
| `tests/fixtures/<flow>/nodes/<node>.json` | Inputs of the node, each with the output and the edge the evaluator gives, and what the edge's bind gives the next node |
| `tests/fixtures/<flow>/run.json` | Inputs of the flow, each with how the evaluator says the run rests, and the answers the run used |
| `tests/fixtures/reads.json`, `scalars.json` | JSON a caller might send, each with what Lean reads it as, or that Lean refuses it |
| `tests/fixtures/provided/<interface>.json` | Arguments to try `Standard` on, and results Lean judged against the contract |
| `tests/test_*.py` | One `unittest` test for each fixture, by name |
| `tests/fixtures/examples/<flow>/<node>.json`, `tests/examples.py` | The [examples](#examples-of-a-body) the binding names for a node, and what runs its body on them. `unittest` doesn't run it |
| `tests/mutation.py` | Breaks each body that has examples in small ways, and runs the examples on each, when the profile has a `mutation` direction |
| `flow-directions.json` | What whoever writes the rest is told: each `effect` or `relation` node and each interface with no default, with its [directions](#the-binding) |
| `flow-manifest.json` | The generator's version, the graph's digest, the binding's digest and what the binding says, the verdict, every file with its SHA-256, each body file with its directions, each provided interface with its direction and its default, and each fixture that couldn't be computed, with the reason |

The package imports only Python's standard library, and needs Python 3.12. An API's two modules are the exception: they
need FastAPI, which `pip install '<package>[api]'` installs, and nothing else imports them.

- **Importing the package lifts Python's limit on the digits of a whole number,** for the whole process, with
  `sys.set_int_max_str_digits(0)`. A whole number of the flow language has no limit, and with Python's limit of
  4,300 digits `to_json("1e5000")` gave `none` where Lean gives the number.
- **`Json` nested deeper than Python's recursion limit raises `RecursionError`,** at about 900 levels by default.
  Lean reads it.

- **The flow is checked first,** with `--proofs`. A flow that is `unsound` isn't emitted. One that is `open` isn't
  emitted unless `--allow-open` is given, and the manifest records which it was.
- **Without `--out`,** the command prints JSON: `files`, each with its `path` and `content`, and `once` on a body
  file, and the `digest`, the `output`, the `verdict`, the `generator`, the `flow`, the `binding` and the
  `bindingDigest`. `binding` is the language, the component and the package. `output` is the
  SHA-256 of `flow-manifest.json`, which lists every file's. It is what [the `emit` verb](service.md#the-service) replies.
- **With `--out`,** a file whose bytes are the same is left alone, and a file the last manifest listed and this
  package doesn't have is removed. Nothing else in the folder is touched. A file that is in the folder, that the
  package also has with other bytes, and that the last emit there didn't write is someone's own: the command refuses
  and writes nothing. Don't edit a generated file: change the flow or the binding, and emit again.
- **`--binding FILE`** is [the binding](#the-binding). Without it the package is named after the flow file and
  follows Python's standard directions.
- **The digest** is the SHA-256 of the flow file's JSON, compact, with each object's keys in order. `flow digest FILE`
  prints it. It reads the JSON and nothing of the flows, so a file with faults has one too.

**Nothing in a checked flow is refused.** Every type, operation and kind of node and edge has Python. Only a name
is refused, with both names in the message: two nodes or two edges of one flow, two flows, or two provided
interfaces whose Python names would be the same, an interface that two flows of one package declare differently, a
flow or node whose name can't be part of a path, and a package named as a module of Python's own library.

## The binding

A flow says what a program does and nothing about a language. A binding says what it is emitted as. It names the
package and what the package exports, and it follows a profile's **directions**. It never holds Python.

A direction is a term of the vocabulary `flow-bind`, or of a language's own, `flow-bind-py`. Both are in
`chthonios-context`. Each direction has a slot, which says what it directs, and one of two modes:

| Mode | Who follows it | What it becomes |
|---|---|---|
| `determined` | The generator. Each is a row of its language's vocabulary, such as `Emit/Py/Vocabulary.lean`, and one with no row is refused by name | Code |
| `instructed` | Whoever writes what the generator can't: a body, or the answer to an interface | Prose, in `flow-directions.json` and in a docstring. It decides no byte of the code, and the generated tests judge what is written |

`--binding` reads the **exported binding**, which `examples/bindings/` has one of for each checked-in package:

```json
{ "binding": "echo-python", "flow": "echo-text", "package": "fading_echo",
  "exports": [ { "name": "echo", "flows": ["echo-text", "echo-words"] } ],
  "bodies": { "<node>": [ DIRECTION ] },
  "profile": { "name": "python-library", "language": DIRECTION, "component": DIRECTION, "naming": DIRECTION,
               "layout": DIRECTION, "tests": DIRECTION, "provides": { "zone.to_instant": DIRECTION },
               "bodies": [ DIRECTION ] } }
```

A `DIRECTION` is `{ "term", "slot", "mode", "label", "comment", "interface"? }`. The `comment` is the instruction.
Only `package`, and the profile's `language` and `component`, are required.

| Slot | Python's directions | Does |
|---|---|---|
| `language` | `flow-bind-py:python-3-12` | The package needs Python 3.12 |
| `component` | `flow-bind:library` | The package is a library |
| `naming`, `layout`, `tests` | `flow-bind-py:pep-8`, `src-layout`, `unittest` | What the generator does. Each has one direction yet |
| `command` | `flow-bind-py:argparse` | How a command line is built. A binding has a command only when its profile has this |
| `api` | `flow-bind-py:fastapi` | How an API is built. A binding has an API only when its profile has this |
| `provides` | `flow-bind-py:standard-library`, `earlier-instant`, `later-instant`, and `flow-bind:supplied` | Says what answers a [provided interface](#what-you-supply) |
| `body` | Any, each `instructed` | Tells the author of a body how to write it |
| `mutation` | `flow-bind-py:ast-mutation` | How a body is broken to try its [examples](#examples-of-a-body). Without it none is |

- **`provides`** is by the interface's name. `standard-library` answers an interface with Python's library.
  `zone.to_instant` takes `earlier-instant` or `later-instant`, which say which instant a local time gives where it
  comes twice. `supplied`, or any other `instructed` direction, leaves the package with no answer: `Standard` raises
  `NoAnswer` for it. An interface that isn't listed takes `standard-library` where Python's library answers it,
  `earlier-instant` for `zone.to_instant`, and `supplied` otherwise.
- **`bodies`** in the profile is for every `effect` and `relation` node. In the binding it is for one node, by its
  name, or `<flow>/<node>` for a node of a flow the bound one runs. The profile's come first, and a direction that
  is in both counts once.
- **`exports`** gives the package names of its own. A name with one flow is that flow's `run`. A name with several
  is one function, which runs the flow whose input the value is of. The order they are written in changes nothing. `tests/test_exports.py` holds each name to the
  run fixtures of each flow it stands for.
- **`flow`** is the flow the binding is of. `flow emit` refuses to follow it for another.
- **The binding's digest** is the SHA-256 of what the binding says: a determined direction by its term alone, an
  instructed one with its text, and nothing for a direction that is the standard one. Two bindings with the same digest
  give the same package. The other way doesn't always hold: a node written as `<node>` and as `<flow>/<node>`, or a
  direction for an interface no flow calls, changes the digest and nothing else. It is `bindingDigest` in the manifest and in what the command prints.
- **A file with no profile is refused.** The three words of the first generator, `language`, `component` and
  `package`, are no longer a binding.

These are refused, each with the name in the message:

- A determined direction that has no row, such as another language's.
- A term that isn't `vocabulary:name`, or a name of the binding or the profile that isn't of letters, digits, `-`, `_`
  and `.`. Both are written into docstrings.
- An instructed direction for `language`, `component`, `naming`, `layout` or `tests`. Nothing would follow it.
- A direction in a field of another slot, or a `provides` direction for another interface than its row's, whatever
  the file says.
- `standard-library` on an interface Python's library can't answer, or on `zone.to_instant`.
- An instructed direction with no comment, and a `body` direction that isn't instructed.
- A field the binding, the profile or a direction doesn't have.
- An exported name that the package has already, as a name or as a module such as `types` and `bodies`, that
  `_exports.py` uses itself, such as `isinstance`, that Python keeps, that starts with `_`, or that is `run`. A name
  twice, or a flow the package doesn't hold.
- One name for several flows where a flow's input isn't a record, or two of them take the same record: no value
  would say which flow it is for.
- A `bodies` entry for a node the flows don't have, or for one the generator writes itself, and two entries whose
  names differ only in case.

### Examples of a body

The generated tests hold a body to its node's types and `ensures`. A body that returns one constant can pass them.
Examples say what the body must do: for this input, exactly this output. The binding names them by node in `judgedBy`:

```json
"judgedBy": { "check-item/check-claim": {
  "name": "check-claim-examples", "flow": "check-item", "node": "check-claim", "survivors": 2,
  "cases": [ { "name": "empty-id", "in": { "id": "" }, "out": { "tag": "Failed", "value": { "reason": "no claim id" } } } ] } }
```

On the server they are an `Examples` of their own, so one set judges the node's body in every language.
`examples/examples/check-claim.json` is such a set, and `examples/bodies/` has bodies that pass it.

- **An `out` of `null`** says the body must give no answer.
- **An output is compared as the package writes it,** in every language: the order of a record's fields doesn't
  matter, and a `Decimal` of `1.50` isn't `1.5`. Write the form the body must give.
- **`shown`** says whether whoever writes the body may see the example. It is false unless given. The name of a hidden
  one that fails is printed, and what it asks for isn't.
- **`survivors`** is the most small breaks of the body that may pass every example. Without it they are only reported.
- **`chth-ctx flow judge`** runs the package's tests, the examples and the breaks, and says whether the body is
  accepted. It is in `chthonios-context-agents`, and reads how from `tests` in the manifest.
- **A body that isn't written** fails its examples, and skips the generated tests.

`flow emit` refuses an `in` or an `out` that isn't of the node's type, an `out` that breaks the node's `ensures`, two
examples with one name or one input, a set with none, and examples for a node that has no body. It names the example.
Where an `ensures` calls a provided interface, the package's own tests hold the output to it instead.

A binding names its language, and the generator for that language writes the package. This page describes Python's.
Three more write the library with its tests, and a command and an API where the binding names them:

| Language | Vocabulary | Command | API | Page | Its packages | Run their tests |
|---|---|---|---|---|---|---|
| JavaScript | `flow-bind-js` | `parseArgs` of Node | Express, or Hono | [emit-js](emit-js.md) | `examples/emitted/js/` | `tools/test_emitted_js.sh` |
| Java | `flow-bind-java` | picocli | A Spring Boot starter | [emit-java](emit-java.md) | `examples/emitted/java/` | `tools/test_emitted_java.sh` |
| Rust | `flow-bind-rs` | clap | An axum router | [emit-rs](emit-rs.md) | `examples/emitted/rs/` | `tools/test_emitted_rs.sh` |

Each runs its language's tools in the image that `tools/lang-images.env` names, so nothing is installed. Every
language reads the same fixtures, which Lean computed. [Emit a flow in another language](emit-a-language.md) says
how one is added.

`flow directions` prints the rows, the interfaces each language's library answers, and the words of `supplied`.
`examples/bindings/rows.json` is that output, and `tools/test_directions.py` holds it to the vocabularies.

## An interface

The package is a library: it works with Python's types and knows no content type. An interface is a layer over it,
and the only part that knows of arguments, streams and exit codes. The binding lists them:

```json
"interfaces": [ { "kind": "command", "name": "fading-echo",
                  "operations": [ { "flow": "echo-text", "content": "text",
                                    "plain": { "Spoken": "text" }, "quiet": ["echo-words/silent"] } ] } ]
```

A command fronts one flow, which is the bound one or a flow it runs. The graph gives the switches. The binding gives
what the graph can't, and nothing is guessed:

| Field | Says |
|---|---|
| `content` | The field of the flow's input that plain text fills. It must be `Text` |
| `plain` | By the case of an ending: the `Text` field of its value that is written as plain text |
| `fails` | The endings, by case, that mean failure |
| `quiet` | The handoffs that are a quiet success, each by its node, or `<flow>/<node>` for a node of a flow the command's flow runs |

A quiet handoff is an acknowledgement. The echo, given no words, hands off at `silent`: it writes nothing and its
exit code is 0.

| Input | Comes from |
|---|---|
| Each field but the content field | A switch, `--` and the field's words with `-` between. A field that isn't optional must be given |
| A `Text` field, or a scalar that is written as a JSON string | The switch's text |
| A `Bool` | `--name` or `--no-name` |
| Any other field | The switch's text, read as JSON |
| The content field | Whatever follows the switches, joined by a space. With nothing there, standard input, less one final newline |
| `--json`, or `--input FILE` | The whole input as JSON, from standard input or the file. No other argument goes with it. `--json` also writes the result as JSON |
| No content field | The switches build the input. With no switch given, it is read as JSON from standard input |
| An input that is no record | JSON only |

Standard input and output are UTF-8, whatever the locale. A result is the ending's plain field and a newline, or the
rest as `flow run` prints it.

| Exit code | When |
|---|---|
| 0 | The run ended, or handed off quietly |
| 1 | It ended at an ending in `fails` |
| 2 | The arguments are wrong |
| 3 | The input isn't of the flow's type, isn't JSON or isn't UTF-8, or a body broke its node's contract |
| 4 | The run rests without ending. The rest is written as JSON |
| 5 | A body nobody has written was reached. The message names the node |
| 141 | Whoever was reading the result stopped reading |

A command runs its flow with the body files and with `Standard`. Its tests have a case for each run fixture of a
flow that needs neither, and none for a flow that does: those fixtures were run with answers the command hasn't.

These are refused, each with the name in the message: an interface that is no `command` or `api`; a command with a profile that has no `command` direction; a name that isn't of small letters, digits and
`-`; a flow the package doesn't hold; a `content` or `plain` field that isn't there or isn't `Text`; a `plain` or
`fails` case that ends no run; a `quiet` node that isn't a handoff; and a field whose switch would be `--json`,
`--input`, `--help` or another field's.

A binding with no interfaces emits the files it did before there were any, and has the same digest.

## An API

A binding has one API at most. Its `name` is its title, and it fronts one flow or more, each once, with the same
four fields a command's operation has:

```json
{ "kind": "api", "name": "Fading echo",
  "operations": [ { "flow": "echo-text", "content": "text",
                    "plain": { "Spoken": "text" }, "quiet": ["echo-words/silent"] } ] }
```

Each operation is `POST /<flow>`. The generator writes `openapi.json` from the flow's types, with a schema for each
type by its name in `types.py`, and the application serves that document at `/openapi.json` and derives none of its
own. A schema says a type's JSON form and is never stricter than the library: it names a scalar's `format`, and the
library decides.

| Request | Is |
|---|---|
| `application/json` | The flow's input |
| `text/plain`, where `content` is named | The content field, as UTF-8, less one final newline. The input's other fields are query parameters, named as the fields are. A `Text` field, or a scalar written as a JSON string, is the parameter's text, and a `Bool` or a whole number is read as JSON. An optional field of another type is left out |

A Pydantic model sees a body first and the library's codec reads it after, from the bytes that were sent, so the
library alone decides what a value is. The reply is written by the codec.

| Reply | Is |
|---|---|
| JSON | The rest, as `flow run` prints it |
| Plain text | An ending's `plain` field, exactly. It is given when `Accept` names `text/plain` and not `application/json`. When `Accept` names neither or both, the reply is in the request's content type |

| Status | When |
|---|---|
| 200 | The run ended |
| 204 | It handed off quietly. No body |
| 400 | It ended at an ending in `fails`. The body is the rest |
| 415 | The content type isn't one the operation takes |
| 422 | The input isn't of the flow's type, isn't JSON or isn't UTF-8, or a body broke its node's contract. The body is in the shape FastAPI gives its own refusals |
| 202 | It rests waiting, or handed off where it isn't quiet. The body is the rest |
| 501 | It rests unanswered or with no edge, or a body nobody has written was reached |

`pyproject.toml` gains two groups: `api`, which is FastAPI, and `api-tests`, which is the HTTP library its test client
needs. No server is a dependency. To serve one by hand: `pip install '.[api]' uvicorn`, then
`uvicorn <package>.api:app`.

These are refused as well: a second API; a flow twice in one; an API with a profile that has no `api` direction; a
title that is empty, longer than 80 characters or of more than one line; and `content` where a needed field of the
input fits no query parameter.

## What each type becomes

| Type | In Python |
|---|---|
| `Bool`, `Int`, `Text` | `bool`, `int`, `str` |
| `List T` | `list[T]` |
| A record | A frozen dataclass, with the fields in the flow's order |
| A union | A frozen dataclass for each case, and an alias for the union. A case wraps what it carries: `Echoed(value)`. A case that carries nothing has no field |
| `T?` | `T \| None` |
| `(T?)?`, which only an expression gives | `Some[T] \| None`, so that the `some` of `none` isn't `None` |
| `Map K V`, `Set T` | `dict[K, V]`, `frozenset[T]`. No code relies on the order one was filled in: JSON is written in the order of the keys |
| `Json` | `Json`, which holds the compact text Lean holds. `Json.of` takes JSON text, `Json.from_json` a parsed value, and `to_json` gives one back |
| `Decimal` | `Decimal(unscaled, scale)`. `1.0` and `1.00` are two values, as they are in the flow language |
| `Float32`, `Float64` | `Float32`, `Float64`, each held as its bits, so that `NaN` equals itself and `-0.0` isn't `0.0`. `value` is Python's `float` |
| `Bytes` | `bytes` |
| `Date`, `Time`, `Instant`, `Duration` | A class of that name that holds one whole number: `days` for a date, `nanos` for the others |
| `Int8` to `UInt64` | `int`, under an alias of that name that holds the range |
| `Uuid`, `Uri` | `str`, under an alias of that name that holds the form |

A name Python can't take is changed, and the JSON keeps the flow's own: `class` is `class_`, a node called `run` is
`run_`, a flow called `json` is the module `json_flow`.

## What each node and edge becomes

| In the flow | In Python |
|---|---|
| A `function` node | `def <node>(input)`, which returns one of the node's cases |
| An `effect` or `relation` node | A field of the flow's `Supplied`: a function from the input to a case, or to `None` for no answer. `_ensures_<node>(input, output)` is its `ensures` as a check |
| A `flow` node | A call of that flow's `run`, whose ending becomes the node's case |
| A `handoff` node | Nothing to call. The run rests there |
| An edge | `_bind_<edge>(input, output)`, which gives the next node's input. `_edges_of_<node>` gives the edges whose guards hold |
| An edge with a `bound` | A budget in the run's state. When it is spent the run goes to the edge's `otherwise` |
| An `each` edge | `_each_<edge>` gives the elements, and the run runs the edge's flow once for each and passes the results to the gathering node |
| A call of a provided interface | `provided.<group>_<name>(…)`, a statement of its own where Lean makes the call |

`run(input, supplied=None, provided=None)` follows the graph in a loop, so a bound of thousands needs no deep
stack. It takes `supplied` only when the flow, or a flow it runs, has an effect or relation node, and `provided` only
when one calls a provided interface. It returns how the run rests, as `flow run` prints it:

| Rest | When |
|---|---|
| `Ended(flow, node, case, value)` | A node gave a case that ends the run |
| `HandedOff(flow, node, input)` | The run reached a handoff node |
| `Waiting(flow, node)` | A gathering node answered `Wait` |
| `Unanswered(flow, node, input)` | A supplied function returned `None` |
| `UnansweredCall(flow, node, interface, arguments)` | A provided interface raised `NoAnswer` |
| `NoEdge(flow, node, output, matching)` | No edge, or more than one, accepts the output. A sound flow never gives this |

`codec.rest_to_json` writes one as `flow run` does.

## What you supply

**Bodies.** Each effect or relation node has a file under `bodies/`, with a function that raises
`NotImplementedError`. Write the body there. Its docstring holds the node's directions as they were when the file
was made, and `flow-directions.json` holds them as they are now. `flow emit` makes the file once and never writes it again, and `--out`
counts it as kept. Without `supplied`, `run` calls the body files. `tests/test_bodies.py` holds each body to its
node's types and `ensures` on the node's fixture inputs, and skips one that isn't written.

**`run` checks every answer.** An answer that isn't one of the node's cases, or that breaks the node's `ensures`,
raises `ContractBroken`. The proofs assume the contract, so nothing proved covers a run past a broken one.

**Provided interfaces.** `Provided` is a `Protocol` with a typed method for each interface the package's flows call.
`Standard` is what `run` uses when it is given no other:

| Interface | `Standard` answers with | Where it has no answer, or chooses |
|---|---|---|
| `regex.matches`, `regex.replace` | `re` | A pattern `re` can't read has no answer. The syntax is Python's |
| `float.add`, `sub`, `mul`, `div`, `sqrt`, `of_decimal`, `to_decimal` | Python's `float`, which is IEEE 754 binary64 | Dividing by zero and the root of a negative give an infinity or `NaN`, where Python alone would raise |
| `hash.sha256` | `hashlib` | |
| `zone.to_local`, `zone.to_instant` | `zoneinfo`, with the system's time zone data | An unknown zone gives `none`. A local time the clocks skip gives `none`, and one that comes twice gives the earlier instant, or the later with `later-instant` |
| `compress.deflate`, `compress.inflate` | `zlib`, as raw DEFLATE | `deflate` uses level 9. `inflate` gives `none` for bytes that aren't one whole stream |
| `locale.upper`, `locale.lower`, `locale.compare` | Nothing | Python's library has no locale data of its own. Each raises `NoAnswer` until you supply it |
| An interface a flow declares | Nothing | It raises `NoAnswer` until you supply it |

This is what the standard directions give. [The binding](#the-binding) may leave any of these to you, with
`supplied`. A default is the binding's choice, and nothing is proved of it. `tests/test_provided.py` holds each to its
interface's type, and to its contract where it has one, on arguments at the edges of the parameters' types. It holds
`hash.sha256` to digests Lean computes, `zone.to_instant` to its direction on a local time that comes twice, and each
contract's check to results Lean judged. `run` doesn't check a
provided answer against its contract.

## What the fixtures hold

**Fixtures are computed, not sampled.** For each function node they are the node's examples, the values at the
edges of its input type, and an input that takes each outgoing edge and one that gives each case. For text those
values are the empty text, one character, a text outside ASCII, and, for each text literal `L` in the node's
transform and edges, `one` `L` `L` `two` `L` `three`. A record varies one field at a time. Every expected value is
what `flow step` or `flow run` gives. A flow's runs start from the same values, and from the inputs its start node's
fixtures found. A node has at most 24 cases from its examples and those values, a flow twice as many, and the
manifest's `cut` lists each file the limit cut short. An edge that no input tried takes, and a case none gives, are
in the manifest's `missing`.

- **An effect or relation node** has pairs of an input and an output, each with whether the output keeps `ensures`.
- **A run through one** is computed under fixed policies: a node answers with its example for that input, or with
  an output at the edges of its type that keeps `ensures`. One policy prefers each case of each node, and in one a
  node gives no answer. One run has an answer that breaks `ensures`, and must raise. Each run carries the answers
  it used, and its test supplies them.
- **Lean doesn't know what a provided interface answers,** so a fixture makes the answers up, and carries them under
  `provided`, in the form `flow run --answers` reads. An answer is a value at the edges of the result's type that
  keeps the contract, and the values are taken in turn. For `hash.sha256` it is the digest. One run has no answers,
  and one is one answer short: each must rest at the call it lacks. A fixture never calls a default.
- **JSON a caller might send** is in `reads.json` and `scalars.json`: a key twice, an element twice, a field left
  out, a number just outside a range. Each is read as Lean reads it, or refused as Lean refuses it.

**What is trusted.** Lean proves nothing about the Python. The fixtures tie it to the evaluator, at the values
above and no others. The Python for each operation is text in `Emit/Py/Ops.lean`, and for each default in
`Emit/Py/Library.lean`. One is added only with a checked-in package whose fixtures exercise it.

Eight packages are checked in under `examples/emitted/`, each emitted with its binding in `examples/bindings/`:

| Package | Of |
|---|---|
| `fading-echo/` | The fading echo. Its binding exports `echo`, one name for its two flows, and has the command `fading-echo`, whose handoff at `silent` is quiet |
| `order/`, `label/`, `corpus-check/` | The order's total, which has the command `order-total` with a switch for each field, the file's label, and the corpus check, whose four bodies aren't written and whose binding gives their authors directions |
| `zones/`, `zones-later/` | `examples/zones.json`, twice. The two bindings differ in one direction, and the packages in one function |
| `ops/` | `examples/emitted/ops.json`, whose nodes call every operation and every standard provided interface |
| `shapes/` | `examples/emitted/shapes.json`: awkward names, bounded loops, effect and relation nodes, `each`, and guards, binds and an `ensures` that call provided interfaces. It is emitted with `--allow-open`: nothing proves apart two guards that call one. One of its bodies is given a direction whose text is hard to carry. Its command `deep` fronts a flow the bound one runs, and lists that flow's ending as a failure |

A test fails when `flow emit` no longer gives exactly these, and the image's build emits them again with the packed
program and runs their tests. After a change to the generator, emit them again and read the difference as the
review of that change:

```bash
./dev.sh lake build flow
tools/emit_golden.sh
tools/test_emitted.sh
```
