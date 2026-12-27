# Emit a flow in another language

`flow emit` writes a package in the language its binding names. Python's generator is `Emit/Py/`. This page says how
to add another, and what a language's generator may and may not touch.

Read the [README](../README.md#emit-a-flow-as-software) first: it says what a package holds and what its tests prove.

## The rule

Only Lean says what a flow means. A generator is Lean that prints text in its language. It never evaluates a flow in
that language, and no test script parses one. Every expected value in a fixture is computed by Lean, and a package is
right when its own tests pass against those fixtures.

Exactness comes before idiom. A decimal keeps its scale, an `Int` has no upper bound, a float is its bits, text is
counted in code points, and `upper` and `lower` change only `a` to `z`. Where the language's own type can't hold that,
the package's runtime carries the code. The README's tables of [types](../README.md#types) and
[operations](../README.md#operations) are the authority.

## What a language owns

| It owns | Holds |
|---|---|
| `Emit/<Language>/` | Its generator, in the namespace `Emit.<Language>` |
| `flow-bind-<language>/` in `chthonios-context` | Its vocabulary's `index.ttl`, `shape.yaml` and `index.md` |
| `examples/bindings/<language>/` | One binding for each checked-in package |
| `examples/emitted/<language>/` | Its checked-in packages |
| `Tests/<Language>*.lean` | Its Lean tests |
| `tools/emit_golden_<language>.sh`, `tools/test_emitted_<language>.sh` | Emit its packages again, and run their own tests |

The folders are `Js`, `Java` and `Rs`, and `js`, `java` and `rs`.

## Where it registers

A language adds its own lines in these places, and changes nothing else in them.

| File | It adds |
|---|---|
| `Emit/Vocabularies.lean` | Its `Vocabulary`, in place of the line that only names it |
| `Emit/Languages.lean` | Its `Emitter` |
| `Tests/Main.lean` | Its tests' `run` |
| `lakefile.toml` | Nothing, unless a new root is needed |

`examples/bindings/rows.json` is what `flow directions` prints. Write it again with that command, never by hand. When
languages are merged, whoever merges them writes it once more.

`Emit/<Language>/Vocabulary.lean`, and whatever it imports, can't import `Emit.Binding`: the binding's reader imports
every vocabulary, and Lean refuses the cycle.

## What it never edits

- Another language's files.
- A neutral module: any `.lean` file directly in `Emit/`, and anything in `Flow/` or `Prove/`.
- The generated files of the pack. Only the Turtle, the shape and the page are sources.
- The `Dockerfile`, `deploy/`, `service/` and the other languages' tool scripts.
- A checked-in package. Emit it again.

**If a neutral module is wrong for your language, stop and say so.** Don't work around it and don't copy it. The fix
is made once, for every language. `tools/test_seam.py` fails when a neutral module imports a language's, or one
language's imports another's.

## The neutral modules

| Module | Gives |
|---|---|
| `Emit/Direction.lean`, `Vocabulary.lean` | `Term`, `Row`, and `Vocabulary`: a language as the binding's reader needs it |
| `Emit/Binding.lean` | The binding, read and checked: `Binding`, `Profile`, `Interface`, `Operation`, `Binding.answers`, `Binding.bodyDirections`, `Binding.digest`, `Binding.words` |
| `Emit/Words.lean` | `nameWords`, `snake`, `camel`, `distinct` |
| `Emit/Graph.lean` | `flowsFor`, `flowNeeds`, `flowCalls`, `nodeExprs`, `edgesOn`, `guardsOf`, `callsAny` |
| `Emit/Boundary.lean`, `Answers.lean`, `Fixtures.lean` | The fixtures: `nodeFixtures`, `suppliedFixtures`, `runFixtures`, `readFixtures`, `scalarFixtures`, `providedFixtures`, and `isSupplied`. `jsonFile` writes one with its stamp, and `generatedJson` is the stamp |
| `Emit/Interface.lean` | `checkOperation`: an interface's words held to the flow |
| `Emit/Command.lean` | `Command`, `checkCommands`, `switchName`, `switchKind`, `cliFixtures` |
| `Emit/OpenApi.lean` | `Api`, `checkApi`, `openApi`, `apiFixtures`. It takes the language's `TypeNames`, so a schema is named as its type is in the code |
| `Emit/Digest.lean`, `Sha256.lean` | `version`, `digestOf`, `sha256Text` |
| `Emit/File.lean`, `Write.lean`, `Languages.lean` | `File`, `writeOut`, `Emitter`, `package`, `checkPackage`, `reply` |

Each of the two fixtures holds `cases` and `refusals`. A case is a run Lean evaluated, given as arguments or as a
request, with the output, exit code or status it must give. A flow that needs a body or a provided interface has no
case. A refusal is the same in every language and for every flow: a switch the command hasn't, a body that isn't
JSON, another method, a number too large to read. `cliRefusals` and `apiRefusals` list them. A command's refusal
fixes the exit code, an empty standard output and a message on standard error. An API's fixes the status. Your tests
read both lists, and fail when `refusals` is empty.

`checkCommands` and `checkApi` take a function that names each command's or route's function in your language.
`checkCommands` keeps `--json`, `--input` and `--help` for the command itself. A command library that adds a switch
of its own, such as `--version`, has it turned off or checks for it itself.

## A vocabulary

`Emit/<Language>/Vocabulary.lean` gives a `Vocabulary`:

- `language`, `group` and `word`: `flow-bind-js:node-22`, `flow-bind-js` and `javascript`.
- `rows`: every determined direction, each with its slot. The Turtle and the shape name the same ones.
- `standard`: the naming, layout and tests a profile takes when it names none. A language with none has no emitter,
  and a binding that names it is refused.
- `libraryAnswers`, `standardAnswer` and `refusesAnswer`: which provided interfaces the package answers itself.
- `refusesPackage` and `packageFor`: the language's rule for a package's name.

A direction is in four places: the Turtle, `shape.yaml`, the rows, and `rows.json`. Change them together. A determined
direction gets a row only with a checked-in package whose fixtures exercise it.

## An emitter

An `Emitter` has `language`, `once` and `package`.

- `package` is given the flow file, its flows, the flow's name, the binding and the verdict. It gives every file of
  the package in order of path, or says why it can't.
- `once` says which paths are a reader's own: a body file, made once and never written again.
- The same flow, binding and generator version give the same bytes, every time.
- Before a generator is asked, `Emit.package` refuses a binding of another flow, a flow or node whose name can't be
  part of a path, and a body for a node that has none. So a generator doesn't.
- After, `checkPackage` holds what it gave: `flow-manifest.json` is there and lists every other file, with
  `"once": true` for exactly the files marked once; every path stays inside the folder; none comes twice; and the
  files are in order of path. The writer, the toolkit and the emit record read those keys.

A package holds what Python's does, in the language's own layout:

| Part | Python's, as the model |
|---|---|
| The types, the codec, a module for each flow, the runtime | `Emit/Py/Types.lean`, `Codec.lean`, `Run.lean`, `Expr.lean`, `Ops.lean`, `Scalars.lean` |
| The provided interfaces and their defaults | `Emit/Py/Provided.lean`, `Library.lean` |
| A body file for each effect or relation node | `bodyFile` in `Emit/Py/Package.lean` |
| The fixtures, copied in as JSON, and tests that read them | `testModule` in `Emit/Py/Package.lean` |
| `flow-manifest.json` and `flow-directions.json` | The end of `package` in `Emit/Py/Package.lean`. Keep their keys |
| The command and the API, in wave 2 | `Emit/Py/Cli.lean`, `Api.lean` |

Every generated file says it is generated, with the graph's digest. `flow-manifest.json` lists each file with its
SHA-256, and marks a body `"once": true`.

## The fixtures

Every language reads the same JSON. The generator computes it once, with the neutral modules, and each package holds
its own copy.

| Fixture | Holds | A test checks |
|---|---|---|
| A node's | `cases`, each with `in`, `out`, `edge` and `next` | The node's function gives `out`, and the run takes `edge` |
| A flow's runs | `cases`, each with `in` and `rest`, and the answers the run was given | A whole run rests where Lean's does |
| `reads.json` | Values with their JSON, and JSON that must be refused | The codec reads and writes as Lean does |
| `scalars.json` | Each scalar type's samples | Each scalar reads, writes, compares and orders as Lean's |
| A provided interface's | Arguments, and results where Lean knows them | A default keeps the interface's type and contract |
| A command's, an API's | Arguments or a request, and the output, exit code or status | The interface layer, in wave 2 |

A test fails with the case's name. A package with a body nobody has written still passes: those cases rest
`unanswered`, as Lean's do.

## How a body is judged

A binding may name examples for a node in `judgedBy`: for this input, exactly this output. A language with a judged
node's package carries what `chth-ctx flow judge` runs. Its vocabulary's `testing` says how, and `Emit.testsJson` puts
that into the manifest as `tests`. `packageWith` refuses a package without it.

| Field | Holds |
| --- | --- |
| `image` | The image with the language's tools, as `tools/lang-images.env` names it |
| `install` | Installs what the tests need and the image lacks. A failure is an error, and says nothing of the body |
| `tests` | Runs the generated tests: the gate. It passes on a body that isn't written |
| `examples` | Runs each judged body on its examples. It fails on a body that isn't written |
| `mutation` | By the mutation direction's term: breaks each judged body, and runs the examples on each break |
| `fixtures` | The folder of the fixtures. `Emit.examplesFiles` gives `examples/<flow>/<node>.json` in it, and a package holds that file as it is |

- **The examples command prints its result as its last line:**
  `{"passed": 8, "of": 8, "failed": [], "contract": [], "notes": []}`. `failed` names each failed example as
  `<flow>/<node>/<name>`. It exits 0 only when `failed` and `contract` are empty. It starts a new line first, because a
  body may have printed one it didn't end. The package's test command doesn't run it, so that a stub passes the gate.
- **`contract` holds a body to its node on inputs that are no example.** When every example passes, the command runs
  each judged body on the cases of `<flow>/nodes/<node>.json`, and names those where it throws, or breaks the node's
  types or its `ensures`. The generated tests skip a body that says it isn't written, and this doesn't.
- **An example no body may satisfy is `{"error": "…"}`,** with exit 2. The command holds each example's own output to
  the node's `ensures` first, with the package's defaults for the provided interfaces, which Lean can't ask.
- **`notes` is all a reader is shown.** A judge never shows what the command prints beside its result, because a body
  may print its input, and that may be a hidden example's.
- **With `FLOW_JUDGE_ONLY` in the environment, both commands are of one node alone.** It holds a judged node as
  `<flow>/<node>`, in lower case. The other judged bodies aren't run, held to their contract or broken. A name that is
  no judged node is `{"error": "…"}` from both, with exit 2.
- **Given the argument `examples`, it runs the examples alone.** The mutation command calls it so.
- **The manifest's `bodies` hold each body as `stub`,** as it is before it is written. When the gate fails, the judge
  runs it again on the stubs, and a gate that fails then too says nothing of the body.
- **The manifest's `bound` names a hidden example and leaves its values out.** The examples fixture alone holds them.
- **Each body's `brief` is for whoever writes it:** `reads`, the generated files that hold the types it works with,
  `ensures`, if the node has one, as the flow writes it, and `examples`, the flow's own. It never holds a hidden example.
- **An output is compared as the codec writes it.** Two outputs are the same when their JSON is the same text. A body
  that gives no answer gives `null`.
- **A body that throws, or that isn't written, fails its example.** The rest still run.
- **What a hidden example asks for is never printed.** One whose `shown` is false is named, and no more.
- **The mutation command prints** `{"breaks": 24, "survivors": [{"file", "line", "change"}]}` as its last line, and
  exits 0 whether or not any survived. It works in a copy, breaks only the judged bodies' files, and gives a file's
  path from the package's folder. A break that doesn't compile or doesn't finish is counted, and hasn't survived.
  When the examples don't all pass on the body as it is, it exits 2.

Each language's binding of the corpus check names `examples/examples/check-claim.json`, and
`examples/bodies/<language>/` holds a body that passes it. `tools/test_judged.sh` judges the stub and that body in each
language, and one body of two. `check-claim.txt` beside the examples says in words what the body must do, for the
description of a stored `Examples`.

## Build and test

Each worktree keeps its own build cache, so that two builds never share one.

```zsh
export FLOW_LAKE=flow-lake-<language>
./dev.sh lake build flow tests
./dev.sh lake test
tools/emit_golden_<language>.sh
tools/test_emitted_<language>.sh
../chthonios-context/.venv/bin/python -I -m unittest discover -s tools -p 'test_*.py'
```

A worktree has no `.venv`. Use the one in the main checkout of `chthonios-context`, by its full path.

`tools/lang-images.env` names the image that holds each language's tools. `tools/test_emitted_<language>.sh` runs the
packages' tests in it. The service's image holds no language's tools, because an emit only prints text.

Write each test first and watch it fail. Python's packages must not change: `tools/emit_golden.sh` then
`git status --short examples/emitted` shows nothing of Python's.
