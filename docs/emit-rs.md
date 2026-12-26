# Emit a flow as a Rust package

`flow emit` writes a Rust package when its binding's profile names `flow-bind-rs:rust-2021`. The generator is
`Emit/Rs/`. Read [Emit a flow in another language](emit-a-language.md) first: it gives the rule every generator keeps.

A Rust package is a library. A binding that names a command adds [a command](#a-command) over it. A binding of Rust
with an API is refused.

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

`upper` and `lower` change only `a` to `z`. The calendar is the runtime's own code.

## Directions

A binding takes the standard profile's directions unless it names others.

| Direction | Slot | Does |
|---|---|---|
| `flow-bind-rs:rust-2021` | language | The 2021 edition, stable Rust, no unsafe code |
| `flow-bind-rs:rust-api-guidelines` | naming | Modules, functions and fields in `snake_case`, types and variants in `CamelCase` |
| `flow-bind-rs:cargo` | layout | A Cargo library, with `num-bigint` at `=0.5.1` |
| `flow-bind-rs:cargo-test` | tests | Tests for Cargo's own runner, with no crate added |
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
| `tests/fixtures/cli/<command>.json` | Lean's cases: the arguments, standard input, the exit code and what is written |

A command's function takes the arguments without the program's name, and standard input, output and error. It gives
the exit code. It exits nothing and reads no environment, so a test calls it in its own process.

```rust
pub fn fading_echo<I, T>(args: I, stdin: &mut dyn Read, stdout: &mut dyn Write, stderr: &mut dyn Write) -> i32
```

The command reads its arguments as [Python's command](../README.md#an-interface) does: a switch for each field,
`--json` and `--input FILE` for the whole input as JSON, and the content field's text after the switches or on
standard input. A switch given twice takes the last value. The exit codes are the same:

| Code | Means |
|---|---|
| 0 | The flow ended, or handed off quietly. A quiet handoff writes nothing |
| 1 | The flow ended in a case the binding lists under `fails`, or the result couldn't be written |
| 2 | The arguments are wrong. clap writes the message |
| 3 | The input isn't the flow's input: not UTF-8, not JSON, or of another type |
| 4 | The run rests without ending |
| 5 | The run reached a body that isn't written. The message names the node |
| 141 | Nobody reads the output |

The help is clap's, so its text differs from Python's. clap's `--version` is off.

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

### Features

clap is behind the package's feature `cli`. The feature is on by default when the binding names a command. Build the
library alone with `cargo build --lib --no-default-features`: it then builds no clap and no binary.

clap is built with its features `error-context`, `help`, `std` and `usage` only, so it writes no colour.

### A binary and no Cargo.lock

A package has no `Cargo.lock`, and a binary built from it takes whatever versions Cargo chooses that day for the crates
clap depends on. Two builds of one package can then hold different code. Whoever ships the binary commits a
`Cargo.lock` beside their own build, or builds with `cargo build --locked` from one they keep.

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

A module's file has the module's name. A flow or a node named `self`, `super` or `crate` is the module `self_`,
`super_` or `crate_`.

To change anything else, change the flow or the binding, and emit again.
