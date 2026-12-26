# Emit a flow as JavaScript

`flow emit` writes a JavaScript package when its binding's profile names the language `flow-bind-js:node-22`. The
generator is `Emit/Js/`. This page says what a package holds, how each type is represented, what each direction
decides, and what a reader of a package may edit.

Read [Emit a flow as software](../README.md#emit-a-flow-as-software) first, then
[Emit a flow in another language](emit-a-language.md).

A package is a library. It has no command and no API yet.

## Emit and test a package

Every command runs from the repository's root. Lean runs in the container, and Node runs in the image that
`tools/lang-images.env` names. Nothing is installed on the machine, and a package needs nothing installed to run or to
test.

```zsh
./dev.sh sh -c 'lake env .lake/build/bin/flow emit examples/order.json order-total \
  --binding examples/bindings/js/order.json --out examples/emitted/js/order'
```

The checked-in packages are in `examples/emitted/js/`, each with its binding in `examples/bindings/js/`.

```zsh
tools/emit_golden_js.sh        # emit every checked-in package again
tools/test_emitted_js.sh       # run each package's own tests, in Node
```

To run one package's tests yourself:

```zsh
. tools/lang-images.env
docker run --rm -v "$PWD/examples/emitted/js/order":/package:ro -w /package "$JS_IMAGE" node --test
```

A test fails with the name of the fixture's case, such as `echo-words, node join: boundary-1`.

## What a package holds

| File | Holds |
|---|---|
| `package.json` | The name, `"type": "module"`, the one export `.`, and `node --test` as its test |
| `src/index.js` | Everything the package exports |
| `src/types.js` | A class for each record and each case of a union |
| `src/codec.js` | How each input, output and ending is read from JSON and written to it |
| `src/<flow>.js` | A flow: a function for each function node, the table of its nodes and edges, and `run` |
| `src/provided.js` | The provided interfaces: the runtime's answers, and each interface's contract. Only when a flow calls one |
| `src/bodies/<flow>/<node>.js` | The body of an effect or relation node. Made once |
| `src/runtime.js` | The scalar classes, the JSON reader and writer, the operations, the runtime's answers and the engine. It is the same text in every package |
| `test/` | The tests, `harness.js` which they share, and Lean's fixtures under `fixtures/` |
| `flow-manifest.json`, `flow-directions.json` | The record of the emit, with the same keys as Python's |

Nothing under `src/` imports a module of Node's or anything that has to be installed. Only the tests import
`node:test`, `node:assert` and `node:fs`.

## Use a package

```js
import { total, TotalInput, TotalInputLinesItem, Decimal, Instant, Ended } from "order";

const order = new TotalInput({
  id: "0b6f1c1e-8a2d-4c57-9d3e-2f4a6b8c0d1e",
  placed: Instant.of("2026-03-01T09:30:00Z"),
  lines: [new TotalInputLinesItem({ sku: "A-1", price: Decimal.of("19.99"), quantity: 3n })],
  terms: 30n,
});
const rest = await total(order);
if (rest instanceof Ended && rest.case === "Priced") console.log(String(rest.value.total)); // 59.97
```

- **A run is asynchronous.** A binding's export, and each flow's `run`, give a promise of where the run rests: `Ended`,
  `HandedOff`, `Waiting`, `Unanswered`, `UnansweredCall` or `NoEdge`.
- **A function node is an ordinary function,** such as `orderTotal.total(input)`. It is synchronous.
- **`run(input, given)`** takes `given.supplied`, a function for each effect or relation node by its name, and
  `given.provided`, an answer for each provided interface the package doesn't answer.
- **`ContractBroken`** is thrown when a body's or an interface's answer breaks what the flow promises for it.
- **To read JSON,** use the codec: `codec.inputs.get("order-total/total").read(runtime.parseJson(text))`. Never use
  `JSON.parse`: it loses an integer beyond 2^53, a decimal's scale and a float's bits. `runtime.writeJson` writes.

## How each type is represented

| Flow type | JavaScript | Note |
|---|---|---|
| `Bool` | `boolean` | |
| `Int`, and `Int8` to `UInt64` | `bigint` | Always, however small. A sized type's range is checked when it is read |
| `Text` | `string` | Counted, cut and ordered by code point, never by UTF-16 unit. `upper` and `lower` change only `a` to `z` |
| `Decimal` | `Decimal`, the runtime's own | An unscaled `bigint` and a scale. `1.0` and `1.00` are equal in order and differ as values |
| `Float32`, `Float64` | `number` | JSON keeps its bits: `-0`, a subnormal, `"NaN"`, `"Infinity"` and `"-Infinity"` |
| `Bytes` | `Uint8Array` | Base64 in JSON |
| `Date`, `Time`, `Instant`, `Duration` | `PlainDate`, `PlainTime`, `Instant`, `Duration`, the runtime's own | To the nanosecond, as `bigint`. JavaScript's `Date` is never used for a value |
| `Uuid`, `Uri` | `string` | Checked when read |
| `Json` | `Json`, the runtime's own | A number keeps its own text |
| `List T` | An array | |
| `Option T` | `null`, or the value | An option of an option holds `Some` for the inner one, so that none and some-none differ |
| `Set T` | A `Set`, in Lean's order of its elements | Use the runtime's functions, such as `runtime.has`: a `Set` compares by identity, and they compare by value |
| `Map K V` | A `Map`, in Lean's order of keys | The same, with `runtime.lookup` and `runtime.put` |
| A record | A frozen object of a class in `types.js` | `new TotalInput({ ... })` |
| A union | A class for each case, with `value` for what it carries | `rest.value instanceof Priced` |

Compare two values with `runtime.equal` and order them with `runtime.compare`. `===` is right only for a `boolean`, a
`bigint` and a `string`.

A NaN is one value. JavaScript doesn't keep a NaN's sign or payload, so every NaN is read, written and ordered as the
positive quiet one.

## Names

A function and a field are in camel case, a class in Pascal case and a file in kebab case. A name that JavaScript
won't take, such as `class`, or that would change what an object is, such as `constructor`, gains a trailing
underscore. Two names that fall together are told apart by a number: `aTotal` and `aTotal_2`. JSON keeps the flow's
own names, whatever the code calls them.

## The directions

The vocabulary is `flow-bind-js` in `chthonios-context`. Its rows are in `Emit/Js/Vocabulary.lean`.

| Direction | Slot | Decides |
|---|---|---|
| `flow-bind-js:node-22` | `language` | The package is ES modules for Node 22 or later. It is what makes the binding a JavaScript one |
| `flow-bind:library` | `component` | The package is a library |
| `flow-bind-js:camel-case` | `naming` | The names, as above. It is the standard, and the only one |
| `flow-bind-js:package-exports` | `layout` | `package.json`, `src/` and `test/`. The standard, and the only one |
| `flow-bind-js:node-test` | `tests` | The tests are for `node --test`. The standard, and the only one |
| `flow-bind-js:runtime` | `provides` | The runtime answers the interface |
| `flow-bind-js:earlier-instant` | `provides`, for `zone.to_instant` | A local time that comes twice gives the earlier instant. The standard |
| `flow-bind-js:later-instant` | `provides`, for `zone.to_instant` | It gives the later instant |
| `flow-bind:supplied` | `provides` | The package gives no answer. Whoever calls `run` gives one in `given.provided` |
| `flow-bind-js:web-standards-only`, `no-network`, `idempotent` | `body` | Nothing in the code. Each is written into the body file's comment, for whoever writes the body |

The runtime answers `regex.matches`, `regex.replace`, `float.add`, `float.sub`, `float.mul`, `float.div`,
`float.sqrt`, `float.of_decimal`, `float.to_decimal`, `hash.sha256`, `compress.deflate`, `compress.inflate`,
`zone.to_local` and `zone.to_instant`. An interface the profile doesn't list takes the runtime's answer where there is
one. `locale.upper`, `locale.lower` and `locale.compare` have none, and are always supplied.

- **`regex.*`** uses `RegExp` with the `u` flag. The pattern and the replacement are JavaScript's, so `$1` names a
  group.
- **`hash.sha256` and `compress.*`** are the runtime's own code, because JavaScript gives them only as promises and a
  provided interface is called in the middle of an expression. `deflate` writes one block of the fixed code. Any
  inflater reads it, and it is larger than zlib's.
- **`zone.*`** uses `Intl.DateTimeFormat`, so it knows the zones the system's data has. An unknown zone has no answer.

## What you may edit

Only a body file, under `src/bodies/`. `flow emit` makes it once and never writes it again, and `flow-manifest.json`
marks it `"once": true`.

- A new body file returns `undefined`, which is no answer. A run that reaches the node rests `Unanswered`, and the
  package's tests pass as they are.
- Write the body to return one of the cases its comment names. It may be `async`.
- The body's comment holds the binding's directions for it.
- `test/bodies.test.js` holds a written body to the node's contract for every input in the fixtures.

Every other file says it is generated. Don't edit one: the next emit writes over the change. Change the flow or the
binding, and emit again.

## Change the generator

| Part | Where |
|---|---|
| Names, and the text helpers | `Emit/Js/Text.lean`, `Types.lean` |
| An expression as JavaScript | `Emit/Js/Expr.lean` |
| An operation's row | `Emit/Js/Ops.lean`, with its function in `Emit/Js/runtime/ops.js` |
| A scalar's row | `Emit/Js/Scalars.lean`, with its class and codec in `Emit/Js/runtime/scalars.js` and `codec.js` |
| A runtime's answer | `Emit/Js/Library.lean`, with its function in `Emit/Js/runtime/library.js` |
| The files of a package | `Emit/Js/Package.lean` |

`Emit/Js/Runtime.lean` holds the files of `Emit/Js/runtime/` as they are. Lake doesn't see a change to one of them, so
build that module again after editing one:

```zsh
./dev.sh sh -c 'rm -f .lake/build/lib/lean/Emit/Js/Runtime.* .lake/build/ir/Emit/Js/Runtime.*; lake build flow tests'
```

`lake test` fails when the built runtime differs from the files, when an operation or a scalar has no row, and when
`flow emit` no longer gives exactly the checked-in packages. After a change, emit them again, read the difference, and
run their tests.
