# Emit a flow as a Rust package

`flow emit` writes a Rust package when its binding's profile names `flow-bind-rs:rust-2021`. The generator is
`Emit/Rs/`. Read [Emit a flow in another language](emit-a-language.md) first: it gives the rule every generator keeps.

A Rust package is a library. A binding that names a command adds [a command](#a-command) over it, and one that names
an API adds [an API](#an-api). Each is a thin layer: the library names neither, and builds without them.

## Emit and test

Run these from the repository's root. Lean runs in the build container, and Rust's tools in the image that
`tools/lang-images.env` names as `RS_IMAGE`. Nothing is installed on the machine.

```sh
tools/emit_golden_rs.sh           # emits each package under examples/emitted/rs again
tools/test_emitted_rs.sh          # runs cargo test in each package
tools/test_emitted_rs.sh zones    # runs it in one
```

`tools/emit_golden_rs.sh` emits each binding in `examples/bindings/rs/`. One package is one command:

```sh
./dev.sh sh -c 'lake build flow >/dev/null && lake env .lake/build/bin/flow emit examples/zones.json zones \
  --binding examples/bindings/rs/zones.json --out examples/emitted/rs/zones'
```

`tools/test_emitted_rs.sh` copies each package inside the container before it builds it. It writes no `target` folder
and no `Cargo.lock` into a checked-in package. The volume `flow-cargo-rs` holds the crates Cargo fetches, and
`flow-target-rs` holds what it builds. The script stops at the first package whose tests fail.

A package has no `Cargo.lock`. `Cargo.toml` pins each crate the package names with an exact version. Cargo chooses
the crates those depend on, so they may move between two builds. The bytes `compress.deflate` gives may then differ
between builds, since `flate2` deflates with a crate of its own. What they inflate to doesn't.

`Tests/RsEmit.lean` holds each checked-in package to what `flow emit` gives. Run `tools/emit_golden_rs.sh` after a
change to the generator, then `./dev.sh lake test`.

The runtime is Rust under `Emit/Rs/runtime/`, which `Emit/Rs/Runtime.lean` reads when it is built. Lake doesn't see a
change to one of those files. A test says so, and this builds the module again:

```sh
./dev.sh sh -c 'rm -f .lake/build/lib/lean/Emit/Rs/Runtime.* .lake/build/ir/Emit/Rs/Runtime.* && lake build flow'
```

## What a package holds

| Path | Holds |
|---|---|
| `Cargo.toml` | The package, its library and its crates, each with an exact version |
| `src/lib.rs` | The modules, and `#![forbid(unsafe_code)]` |
| `src/cli.rs`, `src/bin/`, `src/api.rs`, `src/openapi.json` | [A command](#a-command) and [an API](#an-api), where the binding names one |
| `src/types.rs` | A struct for each record and an enum for each union |
| `src/codec.rs` | Each type's JSON, and `from_text` and `to_text` |
| `src/flows/<flow>.rs` | A function for each node and each edge, and `run` |
| `src/exports.rs` | The names the binding exports |
| `src/provided.rs` | The trait `Provided`, with a method for each provided interface the flows call |
| `src/supplied.rs` | The trait `Supplied`, with a method for each effect or relation node |
| `src/bodies/<flow>/<node>.rs` | A body, made once |
| `src/rest.rs` | `Rest`, `Held`, `NoAnswer`, `Fault` and `Context` |
| `src/json.rs`, `src/rt.rs`, `src/ops.rs` | The runtime: JSON, the scalar types and the operations |
| `tests/` | A test file for each flow, and for the reads, the scalars, the runtime, the exports, the interfaces and the bodies |
| `tests/fixtures/` | Lean's fixtures |
| `tests/judge/` | [What a judge runs](#how-a-body-is-judged), where the binding names examples for a node |
| `flow-manifest.json`, `flow-directions.json` | Every file with its SHA-256, and what a reader is told |

A flow's module has `node_<node>`, `edges_of_<node>`, `ensures_<node>`, `bind_<edge>`, `each_<edge>` and `run`. Each
takes a `Context` and gives a `Result`. `run` gives `Result<Rest, Fault>`: a `Rest` says how the run rests, and a
`Fault` says a node broke its `ensures`, or that a run reached a body that isn't written. No path a value can take
panics.

A name Rust reserves is a raw identifier, such as `r#fn`. `self`, `Self`, `super` and `crate` gain a `_`. Two names
that differ only in case or separator each get a name: the second gains `_2`.

## Types

| Flow type | Rust type |
|---|---|
| `Bool` | `bool` |
| `Int` | `rt::BigInt`, which is `num_bigint::BigInt`, whatever the number's size |
| `Text` | `String`. It is counted and cut in `char`s |
| `Json` | `rt::Json`, which holds the compact text |
| A record | A struct in `types`, with a field for each field |
| `{}` | `rt::Unit` |
| `{ key, value }` and `{ first, second }` | `rt::Entry<K, V>` and `rt::Pair<A, B>` |
| A union | An enum in `types`, with a variant for each case |
| `T?` | `Option<T>` |
| `List T` | `Vec<T>` |
| `Set T` | `rt::BTreeSet<T>` |
| `Map K V` | `rt::BTreeMap<K, V>`, which keeps Lean's order of keys |
| `Rounding` | `rt::Rounding` |

Every type derives `Clone`, `Debug` and `PartialEq`.

| Scalar | Rust type | Notes |
|---|---|---|
| `Int8` to `Int64`, `UInt8` to `UInt64` | `i8` to `i64`, `u8` to `u64` | |
| `Decimal` | `rt::Decimal` | An unscaled `BigInt` and a scale. It keeps its scale |
| `Float32`, `Float64` | `rt::Float32`, `rt::Float64` | Two are equal when their bits are. JSON keeps the bits |
| `Bytes` | `rt::Bytes` | A `Vec<u8>` |
| `Date` | `rt::Date` | Days from 1970 |
| `Time` | `rt::Time` | Nanoseconds from midnight |
| `Instant` | `rt::Instant` | Nanoseconds from 1970 |
| `Duration` | `rt::Duration` | Nanoseconds, as a `BigInt` |
| `Uuid`, `Uri` | `rt::Uuid`, `rt::Uri` | The checked text |

The package reads and writes JSON with its own code in `src/json.rs`. It uses no `serde`.

The reader differs from Lean's in two limits, so that no text can exhaust the stack or the memory:

- It refuses text nested deeper than 513 arrays or objects. Lean reads 10,000 levels.
- It refuses a number whose exponent is above 100,000. An exponent below zero is read whatever its size, except that
  a number other than zero with more than 4,294,967,295 decimal places is refused.

`tests/runtime.rs` holds the reader to both.

A number is kept as it was written: its digits and its power of ten. Reading one computes nothing, so a number that
no typed field asks for costs its length. A typed field does the work when it reads the number.

The library itself still accepts all of this, since a flow's own values may be large:

- A number of any length. An `Int` field that reads one of two million digits converts every digit.
- An exponent up to 100,000. An `Int` or a `Float64` field that reads `1e100000` computes that power of ten.
- A `Json` field holds a number written out in full, as Lean writes it. `1e9999` in a `Json` field is 10,000
  characters.

Whoever passes the library text from a stranger calls `json::bounded` on it first, as the command and the API do. It
refuses a whole number of more than 4,300 digits and an exponent of five digits or more, which are the limits of
Python's layers. A whole number is one written with no point and no exponent. A number with a point is read at any
length, as Python reads it: it is kept as its digits and costs what its text does. `json::bounded` reads the text
once and computes nothing.

A flow with a `Json` field in its input is still given what a request holds, written out. Each `1e9999` in that
field is seven bytes of the body and about 20 kB of memory. A deployment that serves such a flow sets a smaller
[body limit](#what-a-deployment-may-set): at 64 KiB a request can hold about 180 MB.

These are measured on the API of a release build, with one request to a router just started:

| Body | Reply | Time | Peak memory |
|---|---|---|---|
| `{"text":"a"}` | 200 | under 1 ms | 3 MB |
| A decimal of 2,097,100 places, in a field the flow doesn't have | 200 | 9 ms | 20 MB |
| The same decimal in a `Json` field | 200 | 10 ms | 20 MB |
| A whole number of 4,301 digits | 422 | under 1 ms | 3 MB |
| 299,000 of `1e9999`, 2 MiB, in a field the flow doesn't have | 200 | 36 ms | 34 MB |
| 10,000 of `1e9999`, 70 kB, in a `Json` field | 200 | 33 ms | 199 MB |
| 100,000 of `1e9999`, 700 kB, in a `Json` field | 200 | 0.43 s | 1.97 GB |
| 299,000 of `1e9999`, 2 MiB, in a `Json` field | none | 1.3 s | The process is stopped at a limit of 6 GB |

`upper` and `lower` change only `a` to `z`. The calendar is the runtime's own code.

## Directions

A binding takes the standard profile's directions unless it names others.

| Direction | Slot | Does |
|---|---|---|
| `flow-bind-rs:rust-2021` | language | The 2021 edition, stable Rust, no unsafe code |
| `flow-bind-rs:rust-api-guidelines` | naming | Modules, functions and fields in `snake_case`, types and variants in `CamelCase` |
| `flow-bind-rs:cargo` | layout | A Cargo library, with `num-bigint` at `=0.5.1` |
| `flow-bind-rs:cargo-test` | tests | Tests for Cargo's own runner, with no crate added |
| `flow-bind-rs:clap` | command | A command line with `clap` at `=4.6.10`, behind the feature `cli` |
| `flow-bind-rs:axum` | api | A router with `axum` at `=0.8.9` and `tokio` at `=1.55.0`, behind the feature `api`. Its tests add `tower` at `=0.5.3` and `http-body-util` at `=0.1.5` |
| `flow-bind-rs:standard-library` | provides | Answers `float.*` with `f64` |
| `flow-bind-rs:regex-crate` | provides | Answers `regex.*` with `regex` at `=1.13.2` |
| `flow-bind-rs:sha2-crate` | provides | Answers `hash.sha256` with `sha2` at `=0.11.3` |
| `flow-bind-rs:flate2-crate` | provides | Answers `compress.*` with `flate2` at `=1.1.11` |
| `flow-bind-rs:chrono-tz-earlier-instant` | provides | Answers `zone.*` with `chrono-tz` at `=0.10.4` and `chrono` at `=0.4.46`. A local time that comes twice gives the earlier instant. A year of 2100 or later has no answer |
| `flow-bind-rs:chrono-tz-later-instant` | provides | The same, and gives the later instant |
| `flow-bind-rs:no-unsafe`, `flow-bind-rs:no-network`, `flow-bind-rs:idempotent` | body | Prose for whoever writes a body. They decide no byte of the code |

`Cargo.toml` lists a crate only when the binding takes its direction for an interface the flows call.

An interface with a direction that answers it has that answer as the default of its method in `Provided`. A caller may
still implement the trait and write another. An interface with `flow-bind:supplied` is a method with no default, so a
caller must write it. No direction of Rust's answers `locale.*`.

When every interface has a default, the package has `Standard` and `Context::standard()`. Otherwise a caller builds a
`Context` with `Context::new`, from its own `Provided` and a `Supplied`.

Nothing is proved of a default. `tests/provided.rs` holds each to its type and its contract, `hash.sha256` to digests
Lean computes, and `zone.to_instant` to which instant its direction gives. Three tests there reach what no fixture
does: `compress_round_trip`, `regex_replacement` and `zone_years`.

### Regular expressions

`regex.*` is the crate `regex`, and reads a pattern and a replacement as that crate does. A package in another
language reads them as its own library does, so the same flow can answer differently.

In a replacement:

- `$1` and `${name}` stand for a group. `$1st` is the group named `1st`, which is empty when there is none: write
  `${1}st`.
- `$$` is a dollar sign.
- A backslash is itself. `\1` is not a group.

A pattern differs from Python's `re` in these ways:

- `$` matches only at the end of the text. `^a$` doesn't match `a` followed by a line feed.
- `\Z` is not read. `\z` is the end of the text.
- There is no backreference and no look-around. A pattern with one has no answer.
- `\d`, `\w` and `\s` follow Unicode, and `.` doesn't match a line feed.
- An empty match is replaced wherever one is found: replacing `a*` in `baaac` with `-` gives `-b-c-`.
- A pattern too large for the crate has no answer.

### Compression

`compress.inflate` gives none for bytes that aren't one whole raw DEFLATE stream. It grows its output until the
stream ends, whatever the size, so a caller that inflates bytes it doesn't trust sets its own limit first.

### Time zones

`zone.*` is the crates `chrono-tz` and `chrono`.

- The crate's rules for a zone end with the year 2099. Past it the crate leaves daylight time out. So a local time
  or an instant of the year 2100 or later has no answer: the run rests, unanswered.
- Before a zone's first rule, the answer is the zone's local mean time, as the zone's data gives it. Noon on 1 July
  1800 in `America/New_York` is `1800-07-01T16:56:02Z`.
- A zone the crate doesn't have gives none, and so does a local time that the clocks skip.

## A command

A profile that takes `flow-bind-rs:clap` for `command` lets its binding name commands. Each command is a binary of
the package, a function in the library's module `cli`, and a file of cases.

| Path | Holds |
|---|---|
| `src/cli.rs` | A function for each command, named after it: `cli::fading_echo` for `fading-echo` |
| `src/bin/<command>.rs` | The binary. It calls the command's function and exits with its code |
| `tests/cli.rs` | The command's tests |
| `tests/fixtures/cli/<command>.json` | Lean's cases: the arguments, standard input, the exit code and what is written. Its `refusals` are what every language's command refuses, each with its exit code |

A command's function takes the arguments without the program's name, and standard input, output and error. It gives
the exit code. It exits nothing and reads no environment, so a test calls it in its own process.

```rust
pub fn fading_echo<I, T>(args: I, stdin: &mut dyn Read, stdout: &mut dyn Write, stderr: &mut dyn Write) -> i32
```

The command reads its arguments as [Python's command](../README.md#an-interface) does: a switch for each field,
`--json` and `--input FILE` for the whole input as JSON, and the content field's text after the switches or on
standard input. A switch given twice takes the last value. JSON from a stranger is held to
[a request's limits](#types) before it is read. The exit codes are the same:

| Code | Means |
|---|---|
| 0 | The flow ended, or handed off quietly. A quiet handoff writes nothing |
| 1 | The flow ended in a case the binding lists under `fails`, or the result couldn't be written |
| 2 | The arguments are wrong. clap writes the message |
| 3 | The input isn't the flow's input: not UTF-8, not JSON, or of another type |
| 4 | The run rests without ending |
| 5 | The run reached a body that isn't written. The message names the node |
| 141 | Nobody reads the output |

The help is clap's, so its text differs from Python's. clap's `--version` is off. `--help` beside a switch the
command hasn't gives the help and 0, as Python's does.

clap reads some arguments as argparse doesn't:

- `--count -1e3` gives the field `-1e3`. Python's command takes `-1e3` for a switch and gives 2.
- `--count -.5` is 2, since clap takes `-.` for a switch. Python's gives 3: `-.5` isn't JSON.
- The content's words may have switches between them: `a --flag b` is the content `a b`. Python's gives 2.
- `--help` gives 0 even where its text can't be written, as to a full disk.

A command runs with `Context::standard()`. Where the package has an interface with no default, the command gives it
no answer, and a run that calls it rests with code 4.

Run the echo's command in the image:

```sh
. tools/lang-images.env
docker run --rm -v flow-cargo-rs:/usr/local/cargo/registry -v flow-target-rs:/target \
  -e CARGO_TARGET_DIR=/target/fading-echo -v "$PWD/examples/emitted/rs/fading-echo":/package:ro "$RS_IMAGE" \
  sh -c "rm -rf /work && cp -r /package /work && cd /work && cargo run --quiet --bin fading-echo -- --separator ', ' 'hello there world'"
```

It prints:

```text
hello there world, hello there, hello
```

clap is built with its features `error-context`, `help`, `std` and `usage` only, so it writes no colour.

## An API

A profile that takes `flow-bind-rs:axum` for `api` lets its binding name an API. The API is a function that gives an
axum `Router`. It binds no port: whoever calls it serves the router.

| Path | Holds |
|---|---|
| `src/api.rs` | `router`, a function for each operation, and `OPENAPI` |
| `src/openapi.json` | The description, which the generator writes from the flows' types |
| `tests/api.rs` | The API's tests. They call the router in their own process and bind no port |
| `tests/fixtures/api/<package>.json` | Lean's cases: the request, the status and the body. Its `refusals` are what every language's API refuses, each with its status |

```rust
pub fn router<P, S>(provided: P, supplied: S) -> Router
where
    P: Provided + Send + Sync + 'static,
    S: Supplied + Send + Sync + 'static,
```

`provided` answers the provided interfaces, and `supplied` answers for the effect and relation nodes. Pass the
library's `Standard`, where the package has one, and `Bodies`, or your own. The router keeps both, and each request's
run borrows them as its `Context`.

The routes are `POST /<flow>` for each operation and `GET /openapi.json`. A request and a reply are as
[Python's API](../README.md#an-api) has them:

| Status | Means |
|---|---|
| 200 | The flow ended. The body is the rest as JSON, or an ending's plain field as `text/plain` |
| 202 | The run rests without ending: it waits, or it handed off |
| 204 | A quiet handoff. There is no body |
| 400 | The flow ended in a case the binding lists under `fails` |
| 404, 405 | No such path, or a method the path doesn't take |
| 413 | The body is larger than the router takes |
| 415 | The content type isn't one the operation takes |
| 422 | The body or a query parameter isn't the flow's input, or holds a number beyond [a request's limits](#types). `detail` says which and why |
| 500 | The run panicked, as a body someone wrote might. The server goes on |
| 501 | The run rests where nothing answers, or reached a body that isn't written. The message names the node |

A handler takes the request's bytes and reads them with the package's own reader of JSON. It never uses axum's `Json`
or `Query`, and the package's own code uses no `serde`. axum itself brings `serde_core`.

A run is computed on tokio's blocking pool, so a body that waits holds none of the server's own threads. The router
must be served on a tokio runtime.

### Serve it

The package names axum without its default features, so a binary that serves the router adds `tokio` and `http1` to
axum, and `net` to tokio:

```toml
[dependencies]
fading-echo = { path = "../fading-echo", default-features = false, features = ["api"] }
axum = { version = "=0.8.9", default-features = false, features = ["tokio", "http1"] }
tokio = { version = "=1.55.0", features = ["rt", "net"] }
```

```rust
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let runtime = tokio::runtime::Builder::new_current_thread().enable_io().build()?;
    runtime.block_on(async {
        let listener = tokio::net::TcpListener::bind("127.0.0.1:3000").await?;
        axum::serve(listener, fading_echo::api::router(fading_echo::Standard, fading_echo::Bodies)).await?;
        Ok(())
    })
}
```

Served so in the image, with `curl` in the same container:

```text
$ curl -X POST 'http://127.0.0.1:3000/echo-text?separator=%2C+' -H 'content-type: text/plain' --data-binary 'hello there world'
200 text/plain; charset=utf-8
hello there world, hello there, hello
$ curl -X POST http://127.0.0.1:3000/echo-text -H 'content-type: application/json' -d '{"text":5}'
422 application/json
{"detail":[{"loc":["body"],"msg":"field text: expected Text, got 5","type":"value_error"}]}
```

### What a deployment may set

- **The size of a body.** The router takes up to 2 MiB, which is axum's default. Add
  `axum::extract::DefaultBodyLimit::max(bytes)` as a layer to change it. Set it lower where a flow's input has a
  `Json` field: [a number in that field](#types) can cost about 2,800 times its length in memory.
- **Everything about serving.** The address, TLS, timeouts, logging and how many requests run at once belong to the
  binary that serves the router. Add them as tower layers. The package sets none: a run has no time limit of its own.
  Runs are on tokio's blocking pool, which has 512 threads unless the runtime's builder sets `max_blocking_threads`,
  and a queue with no limit behind them. A deployment that must shed load adds a concurrency limit or a timeout.
- **The answers.** Pass `router` your own `Provided` and `Supplied`.

A deployment can't change a route, a status or a body's shape. Change the binding and emit again.

### Where it differs from Python's

- `router` is a function, and Python's `app` is a value. Python builds its own answers, and Rust is given them.
- There is no `/docs` page. `GET /openapi.json` serves the description.
- A path with a slash after it is 404. FastAPI redirects it.
- A body over 2 MiB is 413. FastAPI sets no limit of its own.
- The package's codec is the only reader of a body. A value of the wrong type is 422 with `loc` `["body"]`, and
  the message names the field. Python's models give the field in `loc`.
- A number of a request is held to Python's limits: a whole number of 4,300 digits, and an exponent of four digits.
  A number with a point is read at any length, as it is there.
- Text nested up to 513 levels is read, where nothing reads the field it is in. Python refuses it far sooner: 500
  levels in a field the flow doesn't have are 422 there and are read past here.
- A lone surrogate written as `\ud800` in a body is read as U+FFFD. Python's API gives 422.
- A path with a letter, a digit, `-`, `.`, `_` or `~` escaped is the same path, as in Python's. Any other escape
  stays as it is written: `/echo-text%2F` is 404.
- The description names its schemas with Rust's types. A case's value has the name of its struct.
- The query is read by the module's own code. `&` separates, `+` is a space, and the last of a name is taken.

## Features

Each layer's crates are behind a feature: `cli` for the command and `api` for the API. A feature is on by default
when the binding names its layer. Build the library alone with `cargo build --lib --no-default-features`: it then
builds no clap, no axum, no tokio and no binary. `cargo test --no-default-features` runs the library's tests. It
still builds tower and http-body-util where the binding names an API, since Cargo has no feature for a
dev-dependency.

## A binary and no Cargo.lock

A package has no `Cargo.lock`. A binary built from it takes whatever versions Cargo chooses that day for the crates
that clap, axum and tokio depend on, so two builds of one package can hold different code. Whoever ships a binary
keeps a `Cargo.lock` with their own build and builds with `cargo build --locked`.

## What a reader may edit

A reader edits only the body files, `src/bodies/<flow>/<node>.rs`. `flow emit` makes each once and never writes it
again. Every other file is written again at each emit, and a file the generator no longer makes is removed.

A body takes the node's input and gives a `Result`:

- `Ok(Some(output))` is the node's output.
- `Ok(None)` is no answer. The run rests at the node, unanswered.
- `Err(fault)` stops the run with that fault.

As it is made, a body gives `Err(Fault::NoBody { flow, node })`, whose message is `<node> of <flow> has no body yet`.
A run that reaches it returns that fault, so an unwritten body is never taken for a node with no answer.

`tests/bodies.rs` holds each body to its node's types and its `ensures`, on the inputs of the node's fixtures. It
passes a body that is as it was made, and fails any other fault.

### How a body is judged

A binding may name examples for a node in `judgedBy`, and its profile may take `flow-bind-rs:token-mutation` for
`mutation`. The package then holds what [`chth-ctx flow judge`](emit-a-language.md#how-a-body-is-judged) runs, and
its manifest's `tests` gives each command:

| Step | Command | Does |
|---|---|---|
| `install` | `cargo fetch --quiet` | Fetches every crate the package names and writes `Cargo.lock`. The steps after it are offline, so a crate that can't be had fails here and never looks like a failed test |
| `tests` | `cargo test --quiet --offline` | The gate. It passes on a body that isn't written, and fails on one that doesn't compile |
| `examples` | `cargo run --quiet --offline --example examples` | Runs each judged body on its examples |
| `mutation` | `cargo run --quiet --offline --example mutation` | Breaks each judged body, and runs the examples on each break |

| Path | Holds |
|---|---|
| `tests/fixtures/examples/<flow>/<node>.json` | The node's examples, as every language's package holds them |
| `tests/judge/examples.rs` | The examples program |
| `tests/judge/mutation.rs` | The mutation program, where the profile has the direction |

Both programs are example targets of the package. `cargo test` builds them and never runs them, so a body that
isn't written passes the gate and fails every example. They add no crate.

The examples program gives each example's `in` to the body through the codec, and compares what the body gives with
`out` as the text the codec writes. A decimal keeps its zeros, so `1.5` isn't `1.50`. Any JSON has its names in
order and each number in one form. An optional that is absent is `null`, and so is `Ok(None)`. A body that gives a
fault or panics fails that example, and the rest still run. The last line of standard output is
`{"passed": 8, "of": 8, "failed": [], "contract": [], "notes": []}`, and the exit code is 0 only when `failed` and
`contract` are empty. What a hidden example asks for
is never printed.

The mutation program copies the package to a temporary folder, without `target`, and builds the copy there. It
changes only the judged bodies' files, one place at a time:

| Break | Example |
|---|---|
| A comparison turned round | `==` to `!=`, `<` to `>=` |
| `&&` and `||` swapped | `&&` to `||` |
| An arithmetic sign changed | `+` to `-`, `*` to `+`, `/` to `*`, `%` to `/` |
| A constant changed | `true` to `false`, `3` to `4`, `"text"` to `""`, `'a'` to `'x'`. A macro's format string keeps each place it fills |
| A condition made its opposite | `if a {` to `if !(a) {`. An `if let` is left |
| An answer emptied | `Some(…)` to `None`, where it is given and not matched |

It reads a body as tokens, with the standard library alone, and not as Rust. So some breaks don't compile: each is
counted, and hasn't survived. A `<` or a `>` is broken only with a space on both sides, which is how `rustfmt`
writes a comparison and not a type. Only what is inside a function is broken. The last line of standard output is
`{"breaks": 23, "survivors": [{"file", "line", "change"}]}`. It exits 2 when the examples don't all pass on the
body as it is.

The copy is built once, and each break is compiled in it, one at a time: about a second each for the corpus check.
No two builds run together. Judging `examples/bodies/rs/check_claim.rs` with nothing built before took 18 seconds on a quiet
machine of ten cores. Under a limit of 2 GB with four jobs the mutation step took 12 seconds, and the peak of memory
was 1.1 GB, which the gate's build had reached already. It found 23 breaks, of which one survives. It is `digit - b'0'` to `digit + b'0'`, which gives the same remainder by three.

A module's file has the module's name. A flow or a node named `self`, `super` or `crate` is the module `self_`,
`super_` or `crate_`.

To change anything else, change the flow or the binding, and emit again.
