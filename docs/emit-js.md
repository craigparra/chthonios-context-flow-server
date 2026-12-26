# Emit a flow as JavaScript

`flow emit` writes a JavaScript package when its binding's profile names the language `flow-bind-js:node-22`. The
generator is `Emit/Js/`. This page says what a package holds, how each type is represented, what each direction
decides, and what a reader of a package may edit.

Read [Emit a flow as software](../README.md#emit-a-flow-as-software) first, then
[Emit a flow in another language](emit-a-language.md).

A package is a library. It has no command and no API yet, and a binding that asks for either is refused.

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
| `test/runtime.test.js` | The runtime, held where no fixture reaches: JSON's limits, long inputs, bodies, and the runtime's own answers. It is the same text in every package |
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
- **A provided interface answers at once.** A flow calls one in the middle of an expression, so its method is never
  `async`. `run` throws a `TypeError` when a method returns a promise, and when the provided has no method for an
  interface a flow calls. A method throws `NoAnswer` where it has no answer, and the run rests `UnansweredCall`.
- **To read JSON,** use the codec: `codec.inputs.get("order-total/total").read(runtime.parseJson(text))`. Never use
  `JSON.parse`: it loses an integer beyond 2^53, a decimal's scale and a float's bits. `runtime.writeJson` writes.

## JSON's limits

They are Lean's, so a package reads what `flow run` reads and refuses what it refuses. Each refusal is a `Refused`.

- **Depth.** An array or an object may be 10,000 deep, the outermost being 1. One more is refused. Reading and
  writing keep what is open in a list, so depth never ends in a `RangeError`. Writing has no limit.
- **Exponent.** A number written with an exponent above 100,000 is refused, whatever its digits: `0e100001` is. An
  exponent below zero has no limit, and `1e-99999999999999999999999` is read at once.
- **Names.** An object with one name twice is refused.

## Types

JavaScript's types are in comments, as JSDoc writes them. Nothing has to be installed to read them, and an editor or
`tsc --checkJs` reads them as types.

- A record's class says what it is made from: `@param {{ sku: string, price: import("./runtime.js").Decimal }} fields`.
- A case's class says what it carries, and a union has a name for its cases: `@typedef {Priced | Empty} TotalOutput`.
- Every node's function, every body, every method of the provided, each `run` and each export has `@param` and
  `@returns`. `run` returns `Promise<Rest>`, and `Rest` is the six ways a run rests.

The runtime's own functions have no types yet. `tsc` reads every comment of a package without a fault in one, and
reports only where the untyped runtime meets a typed value.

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
underscore. So does a function, a flow's module or a provided interface's method named `then`: `await import(...)`
takes a module that exports `then` for a promise and waits on it for ever. A binding that exports the name `then` is
refused. Two names that fall together are told apart by a number: `aTotal` and `aTotal_2`. JSON keeps the flow's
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

- **`regex.*`** is JavaScript's `RegExp` in Unicode mode. The pattern is JavaScript's, and so is the replacement: `$1`
  is a group, `$&` the match and `$$` a dollar sign. A pattern that JavaScript can't read has no answer: the method
  throws `NoAnswer`. Nothing guards against a pattern that backtracks without end, so don't run a pattern a stranger
  wrote.
- **`hash.sha256` and `compress.*`** are the runtime's own code, because JavaScript gives them only as promises and a
  provided interface answers at once. `deflate` writes one block of the fixed code. Any inflater reads it, and it is
  larger than zlib's.
- **`compress.inflate`** gives at most 64 MiB, `runtime.INFLATE_LIMIT`. A stream that holds more has no answer: a few
  bytes can ask for any number.
- **`zone.*`** uses `Intl.DateTimeFormat`, so it knows the zones the system's data has. A zone is `UTC`, or a name as
  IANA writes one: an area, a `/` and a place, each part starting with a capital letter, such as `Europe/Paris` or
  `America/Argentina/Buenos_Aires`. An offset such as `+01:00`, an abbreviation such as `EST`, and a name in another
  case such as `america/new_york` have no answer, though Intl takes them. Intl tells a name only from its own list,
  which gives one name for each zone, so a name it knows as another name for a zone, such as `Asia/Kolkata`, is held
  to its capitals alone: `Asia/KOLKATA` is answered. An unknown zone has no answer.

## What you may edit

Only a body file, under `src/bodies/`. `flow emit` makes it once and never writes it again, and `flow-manifest.json`
marks it `"once": true`.

- A new body file throws `NoBody`, with the message `<node> of <flow> has no body yet`. `run` lets it through, so a
  body nobody has written is never taken for a body with no answer. `test/bodies.test.js` skips a body that throws
  it, and the package's other tests pass as they are: they give each run the answers of Lean's fixtures.
- Write the body to return one of the cases its comment names, or `null` for no answer. It may be `async`.
- `undefined` is a `TypeError` that names the node: a function that forgot to return isn't a body with no answer.
- The body's comment holds its input's and its output's types, and the binding's directions for it.
- `test/bodies.test.js` holds a written body to the node's contract for every input in the fixtures.

Every other file says it is generated. Don't edit one: the next emit writes over the change. Change the flow or the
binding, and emit again.

## Change the generator

| Part | Where |
|---|---|
| Names, and the text helpers | `Emit/Js/Text.lean`, `Types.lean` |
| An expression as JavaScript | `Emit/Js/Expr.lean`. Each is one expression. A `let` is a block that names its value on a line of its own, and a record of many fields has each on a line |
| A type as a comment | `jsType` in `Emit/Js/Types.lean` |
| An operation's row | `Emit/Js/Ops.lean`, with its function in `Emit/Js/runtime/ops.js` |
| A scalar's row | `Emit/Js/Scalars.lean`, with its class and codec in `Emit/Js/runtime/scalars.js` and `codec.js` |
| A runtime's answer | `Emit/Js/Library.lean`, with its function in `Emit/Js/runtime/library.js` |
| What no fixture reaches | `Emit/Js/runtime/runtime.test.js`, which every package holds as `test/runtime.test.js` |
| The files of a package | `Emit/Js/Package.lean` |

`Emit/Js/Runtime.lean` holds the files of `Emit/Js/runtime/` as they are. Lake doesn't see a change to one of them, so
build that module again after editing one:

```zsh
./dev.sh sh -c 'rm -f .lake/build/lib/lean/Emit/Js/Runtime.* .lake/build/ir/Emit/Js/Runtime.*; lake build flow tests'
```

`lake test` fails when the built runtime differs from the files, when an operation or a scalar has no row, and when
`flow emit` no longer gives exactly the checked-in packages. After a change, emit them again, read the difference, and
run their tests.
