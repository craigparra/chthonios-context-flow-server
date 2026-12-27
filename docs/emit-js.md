# Emit a flow as JavaScript

`flow emit` writes a JavaScript package when its binding's profile names the language `flow-bind-js:node-22`. The
generator is `Emit/Js/`. This page says what a package holds, how each type is represented, what each direction
decides, and what a reader of a package may edit.

Read [Emit a flow as software](../README.md#emit-a-flow-as-software) first, then
[Emit a flow in another language](emit-a-language.md).

A package is a library. A binding that names a command or an API adds one, as a thin layer over the library: see
[The command](#the-command) and [The API](#the-api). A package whose binding names neither is the library alone.

## Emit and test a package

Every command runs from the repository's root. Lean runs in the container, and Node runs in the image that
`tools/lang-images.env` names. Nothing is installed on the machine. A library and a command need nothing installed to
run or to test. A package with an API names what it needs in `package.json`.

```zsh
./dev.sh sh -c 'lake env .lake/build/bin/flow emit examples/order.json order-total \
  --binding examples/bindings/js/order.json --out examples/emitted/js/order'
```

The checked-in packages are in `examples/emitted/js/`, each with its binding in `examples/bindings/js/`.

```zsh
tools/emit_golden_js.sh        # emit every checked-in package again
tools/test_emitted_js.sh       # run each package's own tests, in Node
tools/test_emitted_js.sh order # run one package's
```

`tools/test_emitted_js.sh` runs a package that names no dependency as it is. It copies a package that names any
inside the container, and runs `npm install --no-audit --no-fund --no-package-lock` in the copy. No `node_modules`
and no lock file reaches a checked-in package. npm's cache is the Docker volume `flow-npm-js`. A name that is no
package under `examples/emitted/js/` ends the script with exit code 2, before anything runs. With no name, it then
runs `tools/test_mounted_js.mjs`, which mounts two packages in one application, and `tools/test_judged_js.mjs`, which
[judges the corpus check's body](#how-a-body-is-judged).

To run the tests of a package with no dependency yourself:

```zsh
. tools/lang-images.env
docker run --rm -v "$PWD/examples/emitted/js/order":/package:ro -w /package "$JS_IMAGE" node --test
```

A test fails with the name of the fixture's case, such as `echo-words, node join: boundary-1`.

## What a package holds

| File | Holds |
|---|---|
| `package.json` | The name, `"type": "module"`, the export `.`, and `node --test` as its test. With a command, its `bin` and the export `./cli`. With an API, its `dependencies` and the exports `./api` and `./openapi.json` |
| `src/index.js` | Everything the package exports |
| `src/types.js` | A class for each record and each case of a union |
| `src/codec.js` | How each input, output and ending is read from JSON and written to it |
| `src/<flow>.js` | A flow: a function for each function node, the table of its nodes and edges, and `run` |
| `src/provided.js` | The provided interfaces: the runtime's answers, and each interface's contract. Only when a flow calls one |
| `src/bodies/<flow>/<node>.js` | The body of an effect or relation node. Made once |
| `src/runtime.js` | The scalar classes, the JSON reader and writer, the operations, the runtime's answers and the engine. It is the same text in every package |
| `src/cli.js`, `bin/<command>.js` | The commands, and a launcher for each. Only with a command |
| `src/api-express.js` or `src/api-hono.js`, `src/openapi.json` | The API, and the description it serves. Only with an API |
| `test/cli.test.js`, `test/api.test.js` | Each layer, held to Lean's cases under `test/fixtures/cli/` and `test/fixtures/api/`, and to what it must refuse |
| `test/` | The tests, `harness.js` which they share, and Lean's fixtures under `fixtures/` |
| `test/fixtures/examples/<flow>/<node>.json`, `scripts/examples.js` | A node's examples, and what runs its body on them. Only when the binding names examples |
| `scripts/mutation.js` | What breaks a judged body to try its examples. Only with examples and a `mutation` direction |
| `test/runtime.test.js` | The runtime, held where no fixture reaches: JSON's limits, long inputs, bodies, and the runtime's own answers. It is the same text in every package |
| `flow-manifest.json`, `flow-directions.json` | The record of the emit, with the same keys as Python's |

The library imports no module of Node's and nothing that has to be installed. Only the layers do: `src/cli.js`
imports `node:fs`, `node:process` and `node:util`, `src/api-express.js` imports `express` and `node:fs`, and
`src/api-hono.js` imports `hono` alone. `lake test` holds each to that.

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

## The command

A binding's `command` interface, with the profile's `command` direction `flow-bind-js:parse-args`, adds a command. Its
arguments, its exit codes and what it writes are [the same as Python's](../README.md#an-interface), and its
tests run the same cases, `test/fixtures/cli/<command>.json`.

```zsh
. tools/lang-images.env
docker run --rm -v "$PWD/examples/emitted/js/fading-echo":/package:ro -w /package "$JS_IMAGE" \
  node bin/fading-echo.js one two three
```

```
one two three
one two
one
```

| Exit code | Means |
|---|---|
| 0 | The run ended, or handed off where the binding says a handoff is quiet. A quiet handoff writes nothing |
| 1 | It ended at an ending the binding says means failure |
| 2 | The arguments are wrong. Standard error has the usage line and what is wrong |
| 3 | The input isn't the flow's: it isn't UTF-8, isn't JSON, or isn't of the input's type |
| 4 | The run rests without ending. Standard output has the rest as JSON |
| 5 | A node has no body yet. Standard error names the node |
| 141 | Whoever was reading the result stopped reading |

- **`bin/<command>.js` is the launcher,** and `package.json` names it as a `bin`. `flow emit` writes a file with no
  mode, so the launcher isn't executable where it was emitted: run it with `node`. npm makes it executable when it
  installs the package, and the command is then on the path by its name.
- **Each field of the input is a switch,** named and typed as the neutral `Emit/Command.lean` says. A switch given
  twice is its last. `--json` reads the whole input as JSON from standard input and writes the result as JSON.
  `--input FILE` reads it from a file.
- **The arguments are read by `parseArgs`, strictly.** A switch the command doesn't have is exit code 2.
- **A switch has its whole name and two dashes,** as in Python. `-n 1` is exit code 2 where the command has `--n`,
  and so is `--sep` for `--separator`. The one letter is `-h`.
- **A value that starts with `-`** is taken as a value when it is a number below zero or holds a space, as Python's
  `argparse` takes it: `--n -5` and `--n=-5` are the same. The number's digits may be any script's, and it may end
  with a newline. Any other is given with `=`, as `--delimiter=-x`.
- **What is wrong is said with the argument as it was given.**
- **Standard input is read as bytes** and decoded as UTF-8 by the command, whatever the locale says. A byte order
  mark is a character like any other, so JSON that starts with one is exit code 3. Standard input isn't read when
  the text is given as words.
- **`--help` and `-h`** write the command's own text and give 0, wherever a switch may stand. After `--` each is
  text, and as a switch's value, as in `--separator --help`, each is exit code 2: give it with `=`. A switch before
  it that is given wrongly, as `--json=1`, is exit code 2. The text starts with `usage: `, as Python's does, and the
  rest differs. `-hx` is the help too: what follows the letter isn't read.
- **A number may be as long as the input is.** A number of 3,000,000 digits is read in a fifth of a second, so the
  command has no limit of its own. The API has one.
- **To call a command in a program,** import its function from the package's `./cli`:
  `await fadingEcho(["one", "two"], { stdin, stdout, stderr })` gives the exit code. The module also exports
  `command(table, argv, io, types)`, which each command is with its own table. The tests call it with a table
  written by hand.
- **A flow that needs a body or a provided interface has no case of Lean's.** Its command's test runs each input of
  the flow's own run fixtures through the library and through the command, and holds the two together. A body that
  isn't written is exactly exit code 5, and standard error is `<command>: <node> of <flow> has no body yet`.
  `examples/emitted/js/corpus-check` is such a package.

## The API

A binding's `api` interface adds an API, built as the profile's `api` direction says. A profile has one.

| Direction | The module | It exports | Needs installed |
|---|---|---|---|
| `flow-bind-js:express` | `src/api-express.js` | `createApp(options)`, which makes an Express application | `express` 5.3.0 |
| `flow-bind-js:hono` | `src/api-hono.js` | `app`, a Hono application, also as the default | `hono` 5.0.6, and `@hono/node-server` 2.2.0 to serve it on Node |

Each module also exports `serve(table, sent, types)`, which reads a request and gives a reply and knows neither
framework. Each route is it with its own table, and the tests call it with a table written by hand.

`flow emit` refuses a package named `express` whose API needs Express, and one named `hono` whose API needs Hono: npm
installs no package into one of its own name.

The routes, the statuses, the content types and the bodies are
[the same as Python's](../README.md#an-api): `POST /<flow>` for each operation, and `GET /openapi.json`.
The description is the neutral `Emit/OpenApi.lean`'s, so it is Python's with JavaScript's names. The tests run the same
cases, `test/fixtures/api/<package>.json`, and compare each reply byte for byte.

| Status | Means |
|---|---|
| 200 | The run ended. The body is the rest as JSON, or the ending's plain field as `text/plain; charset=utf-8` |
| 202 | The run rests without ending: it waits, or it handed off |
| 204 | It handed off where the binding says a handoff is quiet. There is no body |
| 400 | It ended at an ending the binding says means failure |
| 404, 405 | No such path, or the path has no such method. A 405 has `allow` |
| 415 | The content type isn't one the operation takes |
| 422 | The input isn't the flow's. The body says where and why, in the shape the description calls `Problem` |
| 501 | The run rests where nothing answers yet, or a node has no body yet. The body names the node |

To serve an API, install what its `package.json` names, then listen. The packages are checked in with no
`node_modules`, so work in a copy:

```zsh
. tools/lang-images.env
docker run --rm -it -v "$PWD/examples/emitted/js/fading-echo-express":/package:ro -v flow-npm-js:/npm-cache \
  -e npm_config_cache=/npm-cache -p 127.0.0.1:8000:8000 "$JS_IMAGE" sh -c 'cp -R /package /tmp/package && cd /tmp/package \
  && npm install --no-audit --no-fund --no-package-lock \
  && node -e "import(\"./src/api-express.js\").then((m) => m.createApp().listen(8000, \"0.0.0.0\"))"'
```

For Hono on Node, the last line is:

```zsh
node -e "Promise.all([import(\"@hono/node-server\"), import(\"./src/api-hono.js\")]).then(([s, m]) => s.serve({ fetch: m.app.fetch, port: 8000, hostname: \"0.0.0.0\" }))"
```

```zsh
curl -s -X POST http://127.0.0.1:8000/echo-text -H 'content-type: text/plain' --data-binary 'one two three'
curl -s http://127.0.0.1:8000/openapi.json
```

- **A body is read as the bytes that were sent,** decoded as UTF-8, and given to the runtime's own JSON reader. No
  framework's JSON reader and no `JSON.parse` sees it, so an integer beyond 2^53, a decimal's scale and a float's bits
  arrive as they were sent. A reply is written by the codec, as `flow run` prints it.
- **The Hono module imports nothing from Node** and uses only the web's own `Request` and `Response`, so it runs on
  Node, Deno, Bun and Cloudflare Workers as it is. It holds the description's text. The Express module reads
  `src/openapi.json` from its file.
- **`/openapi.json` is the file's own bytes.** Nothing derives a description while running.
- **A path is its route as it is written.** `/echo-text/`, `/ECHO-TEXT` and `/echo-text%2F` are 404. Python redirects
  the first. A percent-encoded letter, such as `/echo%2Dtext`, is each framework's own: Express says 404, and Hono and
  Python take it.
- **A flow's name must be a route as it is written:** letters, digits, `-`, `_`, `.` and `~`. `flow emit` refuses an
  API for a flow with any other name, and for one named `openapi.json`.
- **A number written with an exponent of five digits or more is a 422,** before anything reads it, as in Python's
  API. So is a whole number written with more than 4,300 digits, which is what Python's `json.loads` refuses. A number
  written with a point or an exponent is read whatever its length, and kept as it was written: a fraction of
  3,000,000 digits is read in a quarter of a second. Text that holds a number is never refused for it. The command
  has neither limit.
- **A number in a field the flow doesn't read costs its length.** The library keeps a number as it was written, and
  multiplies ten to its exponent only when a codec asks for it. A body of a million `1e9999` in such a field is read in
  a third of a second.
- **A fault that no request should cause is a 500** with `{"detail":"Internal Server Error"}`. Nothing of the fault is
  sent. The fault is written with `console.error`, in both frameworks, so whoever runs the application reads it.
- **In an Express application whose reply has begun,** a fault is passed on with `next(fault)`, for the application it
  is mounted in to end.
- **Every API is held to the neutral refusals,** the `refusals` of `test/fixtures/api/<package>.json`, which every
  language's API is given: each is a request and its status. A command is held to the `refusals` of its own fixture:
  the arguments, the exit code, nothing on standard output and something on standard error. A test fails where a
  fixture has none.
- **A flow with no case of Lean's** has its operation held to the library, as its command is. A body that isn't
  written is exactly a 501 that names the node.
- **There is no `/docs` page.** Python's API has FastAPI's.
- **A 422's `loc`, `type` and `msg`** are the layer's own for a value the codec refuses: `["body"]`, `value_error` and
  the codec's message. Python's names the field, in Pydantic's words. The status is the same.
- **An escaped half of a surrogate pair** in a JSON string is read as U+FFFD, as the library reads it. Python's API
  refuses it.
- **Dot segments are each framework's own.** `/x/../echo-text` and `/./echo-text` are 404 in Express. Hono is given
  the address the web's `Request` has, which has no dot segments, so both are `/echo-text` there.
  `/x/%2e%2e/echo-text` is 404 in Express, and a 400 of `@hono/node-server`'s own.
- **A request line with a whole address,** as `POST http://other.example/echo-text HTTP/1.1`, is routed by its path
  in both.
- **Two `Content-Type` headers** are Node's first in Express. `@hono/node-server` joins them, and the reply is 415.
- **JSON is read 10,000 deep in a field the flow doesn't read too,** as the library reads it. One deeper is a 422.

### In another application

Each package answers `/openapi.json` and a path for each flow, so two packages in one application each need a path of
their own.

```js
outer.use("/echo", echo.createApp());   // Express
outer.use("/order", order.createApp());

outer.route("/echo", echo.app);         // Hono
outer.route("/loan", loan.app);
```

- **An Express application from `createApp()` answers every request it is given.** A path it doesn't know is its own
  404. Mounted at the root of another application, it must come last: a route added after it is never reached, and a
  second package after it is all 404.
- **`createApp({ fallthrough: true })` leaves a path it doesn't know** to the application it is mounted in, as
  `express.static` does. It still answers `/openapi.json`, its routes, and a 405 for a route's other methods. Two
  packages at one root both answer then, and `/openapi.json` is the first's alone.
- **A Hono application mounted with `route` keeps only its routes.** A path that isn't found is the outer
  application's to answer. Two packages at one root both answer, and `/openapi.json` is the first's alone.

### What a deployment may set

- **A limit on a body's size.** Neither application has one, as Python's has none, and a body of numbers is read
  exactly however long it is. Set one in front of the application. For Express, read the bytes first and mount the
  application after: `outer.use(express.raw({ type: "*/*", limit: "100kb" }), createApp())`. The application takes
  the bytes `express.raw` left. Mounted after any other body parser it can't know what was sent, and says 500. For
  Hono, mount `app` in another with `bodyLimit` from `hono/body-limit` before it:
  `outer.use(bodyLimit({ maxSize: 100 * 1024 })); outer.route("/", app)`. A body over the limit is a 413, and its
  reply is the outer application's. So is the reply to a path that isn't found, in a Hono application that mounts
  `app`.
- **The port, the host, TLS and time limits** are the server's that listens: Node's own for Express, and
  `@hono/node-server` or the platform for Hono.
- **Anything in front:** authentication, logging and rate limits are middleware of the application it is mounted in.
  An Express application made by `createApp()` has `x-powered-by` off and strict, case-sensitive routing on.

### Versions, and no lock file

`package.json` names each dependency with its exact version, and each direction's comment in the vocabulary names the
same. A package has no lock file: `flow emit` prints only what it decides, and a lock file's hashes come from a
registry. So what the dependencies themselves depend on is whatever npm picks on the day of the install. A deployment
that needs the same tree every time runs `npm install` once and keeps its own `package-lock.json` beside the package.
`hono` 5.0.6 and `@hono/node-server` 2.2.0 need Node 22.12 or later, and a package with a Hono API says so in
`engines`.

To move to a new version, change the direction's comment in `flow-bind-js/index.ttl`, `apiProject` in
`Emit/Js/Api.lean` and the bindings under `examples/bindings/js/` together, then emit and run the tests.

## JSON's limits

They are Lean's, so a package reads what `flow run` reads and refuses what it refuses. Each refusal is a `Refused`.

- **Depth.** An array or an object may be 10,000 deep, the outermost being 1. One more is refused. Reading and
  writing keep what is open in a list, so depth never ends in a `RangeError`. Writing has no limit.
- **Exponent.** A number written with an exponent above 100,000 is refused, whatever its digits: `0e100001` is. An
  exponent below zero has no limit, and `1e-99999999999999999999999` is read at once.
- **A number's length has no limit.** The library reads a number of any count of digits, and one written with an
  exponent up to 100,000. It keeps each as it was written, as its digits and a signed exponent, so `1e100000` costs
  eight characters until something asks for it. `writeJson` writes its zeros without multiplying. An `Int` codec
  multiplies it out, since an `Int` has no limit: `1e100000` read as an `Int` is a number of 100,001 digits. A sized
  integer's codec does the same before it refuses. A float's codec refuses a whole number of more than 400 digits
  without multiplying. Only the API bounds what a request may hold.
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
| `flow-bind-js:parse-args` | `command` | A command is built with Node's own `parseArgs`, and is a `bin` of the package |
| `flow-bind-js:express` | `api` | An API is an Express application, and `package.json` pins `express` |
| `flow-bind-js:hono` | `api` | An API is a Hono application, and `package.json` pins `hono` and `@hono/node-server` |
| `flow-bind-js:acorn-mutation` | `mutation` | A judged body is broken in small ways to try its examples, and `package.json` pins `acorn` for development |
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

## How a body is judged

A binding may name examples for a node in `judgedBy`: for this input, exactly this output. The package then holds what
`chth-ctx flow judge` runs, and `flow-manifest.json` names each command in `tests`. The contract every language keeps
is in [Emit to another language](emit-a-language.md#how-a-body-is-judged).

| Command | Does |
|---|---|
| `npm install --no-audit --no-fund --no-package-lock --loglevel=error` | Installs what the package names. A failure says nothing of the body |
| `node --test` | The generated tests: the gate. It passes on a body nobody has written |
| `node scripts/examples.js` | Runs each judged body on its examples. `npm run examples` does the same |
| `node scripts/mutation.js` | Breaks each judged body, and runs the examples on each break. `npm run mutation` does the same |

```zsh
. tools/lang-images.env
docker run --rm -v "$PWD/examples/emitted/js/corpus-check":/package:ro -w /package "$JS_IMAGE" node scripts/examples.js
```

The checked-in corpus check holds a body nobody has written, so this prints
`{"passed":0,"of":8,"failed":[…],"contract":[],"notes":[…]}` and exits with 1. `examples/bodies/js/check-claim.js` is a body that passes all
eight. `tools/test_judged_js.mjs` puts it into a copy and runs both commands.

- **The scripts are under `scripts/`, not `test/`.** `node --test` runs every `.js` file under a folder named `test`,
  and the examples must fail on a stub that the gate passes.
- **An output is compared as the codec writes it.** A record's fields may be given in any order, and an optional that
  is left out is `null`. `1.5` and `1.50` are two decimals, and an empty text is not `null`.
- **A failure is one example's.** A body that throws, gives `undefined`, gives what is no case of the node, or returns
  a promise that never settles fails that example, and the rest run. What a body throws after it has answered fails
  the example that is running then, or the one before. A body that can't be read fails each of its examples.
- **A body that never returns stops the examples.** Nothing in the process can end a loop, so the judge's own limit
  does, and the judge reports an error.
- **A hidden example's values are never printed.** A shown example's failure says what the body gave and what was
  asked. A hidden one is named, and no more.
- **`scripts/mutation.js` works in a copy,** in the system's temporary folder, and removes it. It writes nothing in
  the package's folder and uses `node_modules` where it is.
- **It breaks only the judged bodies' files,** one change at a time: a comparison turned round, `&&` swapped with
  `||`, an arithmetic sign changed, a number, a text or a boolean changed, a condition made its opposite, a `return`
  or an arrow's expression made `null`. It leaves alone what a module is imported from, a member's own name, a
  template, a regular expression and an assignment's sign.
- **A break that can't be read, or that doesn't finish in 30 seconds, is counted** and hasn't survived.
- **`acorn` reads the body, and nothing else is installed for it.** `package.json` names `acorn` 8.19.2 exactly under
  `devDependencies`, only when the profile has the `mutation` direction and the binding names examples. A body never
  imports it.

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
| The command | `Emit/Js/Cli.lean`, with what reads the arguments in `Emit/Js/runtime/cli.js` and its tests in `cli.test.js` |
| The API | `Emit/Js/Api.lean`. `Emit/Js/runtime/api.js` reads a request and writes a reply, and knows neither framework. `api-express.js` and `api-hono.js` each hand a request over and take a reply back. The tests are `api.test.js`, with `api-express.test.js` or `api-hono.test.js` |
| How a body is judged | `Emit/Js/runtime/examples.js` and `mutation.js`, which a package holds under `scripts/` with its judged bodies written in. `tools/test_judged_js.mjs` holds both to the corpus check |
| The files of a package | `Emit/Js/Package.lean` |

`Emit/Js/Runtime.lean` holds the files of `Emit/Js/runtime/` as they are. Lake doesn't see a change to one of them, so
build that module again after editing one:

```zsh
tools/build_js.sh
```

The script first checks that the container sees each file at the size the machine has, and stops if it doesn't: a
build right after an edit once held a file's new text cut at its old length. Run it again then.

`lake test` fails when a built text differs from its file, for every file of `Emit/Js/runtime/`, when an operation or a scalar has no row, and when
`flow emit` no longer gives exactly the checked-in packages. After a change, emit them again, read the difference, and
run their tests.
