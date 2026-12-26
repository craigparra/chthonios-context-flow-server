# Emit a flow as a Java library

`flow emit` writes a Java library when its binding's language is `flow-bind-java:java-21`. The generator is
`Emit/Java/`. The package is a Maven project for Java 21. The library depends on nothing but the JDK, and its tests
use JUnit 5.

Read the [README](../README.md#emit-a-flow-as-software) first: it says what a package holds and what its tests prove.
[Emit a flow in another language](emit-a-language.md) says what a language's generator may touch.

## Emit and test

Emit one flow with its binding:

```zsh
./dev.sh lake env .lake/build/bin/flow emit examples/fading-echo.json echo-text \
  --proofs examples/fading-echo.proofs.json \
  --binding examples/bindings/java/fading-echo.json --out examples/emitted/java/fading-echo
```

Emit every checked-in Java package again, and run their tests:

```zsh
tools/emit_golden_java.sh
tools/test_emitted_java.sh
```

`tools/test_emitted_java.sh` runs `mvn -q -B test` for each package, in the image `tools/lang-images.env` names. It
copies each package inside the container first, so Maven's `target` folder is never left in a checked-in package. It
keeps what Maven downloads in the Docker volume `flow-m2-java`. It stops at the first package whose tests fail.

To test one package by hand, copy it out of the checkout and run `mvn test` in the copy.

## The binding

A binding with a Java profile has no `interfaces` yet: `flow emit` writes the library alone.

`package` is a Java package of two segments or more, such as `flows.fadingecho`. Each segment is small letters and
digits, starts with a letter and is no word Java keeps. No segment is `bodies` or `runtime`: the package's own folders
have those names. The Maven `groupId` is all but the last segment, and the `artifactId` is the last.

| Direction | Slot | It decides |
|---|---|---|
| `flow-bind-java:java-21` | `language` | The package is written for Java 21 |
| `flow-bind-java:java-conventions` | `naming` | Classes are in capitalised words, methods and fields start small, constants are in capitals |
| `flow-bind-java:maven` | `layout` | `pom.xml`, `src/main/java`, `src/test/java`, and the fixtures in `src/test/resources/fixtures` |
| `flow-bind-java:junit-5` | `tests` | JUnit 5 through Maven Surefire. Each fixture is a dynamic test, named after its case |
| `flow-bind-java:standard-library` | `provides` | `Standard` answers the interface with the JDK's own library |
| `flow-bind-java:earlier-instant` | `provides`, for `zone.to_instant` | Where a local time comes twice, `Standard` gives the earlier instant. It is the default |
| `flow-bind-java:later-instant` | `provides`, for `zone.to_instant` | Where a local time comes twice, `Standard` gives the later instant |
| `flow-bind-java:standard-library-only`, `no-network`, `idempotent` | `body` | Nothing. Each is instructed: it is prose for whoever writes a body |

`flow-bind:supplied` leaves an interface with no default. `standard-library` is refused for `zone.to_instant`, which
takes one of the two directions of its own.

## What the package holds

| Path | Holds |
|---|---|
| `pom.xml` | The Maven project. Its one dependency is JUnit, in the `test` scope |
| `src/main/java/<package>/<Flow>.java` | A class for each flow: a static method for each function node, and `run` |
| `src/main/java/<package>/<Type>.java` | A file for each record, case and union |
| `src/main/java/<package>/Codec.java` | A `Wire` for each type: from JSON and to JSON, as the flow language reads and writes it |
| `src/main/java/<package>/Exports.java` | The names the binding exports, each a static method |
| `src/main/java/<package>/Provided.java`, `Standard.java`, `Contracts.java` | The provided interfaces, their defaults, and their contracts as checks |
| `src/main/java/<package>/runtime/` | The classes every package holds: `Json`, `Wire`, `Ops`, `Scalars`, `Order`, `Bytes`, `Duration`, `Uri`, `Rest`, `Step`, `Case`, `ContractBroken`, `NoAnswer` |
| `src/main/java/<package>/bodies/<flow>/<Node>Body.java` | A body for each effect and relation node. Each is made once |
| `src/test/java/<package>/` | A test class for each flow, and `ReadsTest`, `ScalarsTest`, `ProvidedTest`, `BodiesTest`, `ExportsTest`, `Fixtures` and `Given` |
| `src/test/resources/fixtures/` | The fixtures. Lean's evaluator computed every expected value in them |
| `flow-manifest.json`, `flow-directions.json` | The same records a Python package has, with the same keys |

Every generated file names the generator's version and the graph's digest in its first lines. A body file says
instead that it is made once.

A name that Java keeps gains `_`, as `class_`. A flow or type named as a class of Java's or of the runtime's is renamed:
the flow `json` is the class `JsonFlow`, and the type `Object` is `Object2`. Two names that differ only in case or in a
separator get a number, because they would be one file on some disks.

## Types

| Flow language | Java | Notes |
|---|---|---|
| `Bool` | `boolean`, or `Boolean` in a list or an `Optional` | |
| `Int` | `BigInteger` | Always. It has no upper bound |
| `Int8` to `UInt64` | `BigInteger` | The codec and the conversions hold each to its range |
| `Text` | `String` | Counted, cut and ordered in code points, by `Ops` and `Order` |
| `Decimal` | `BigDecimal` | It keeps its scale: `1.10` stays `1.10`. `==` is `equals`, so `1.0` isn't `1.00`. `<` is `compareTo` |
| `Float64`, `Float32` | `double`, `float` | Equal when their bits are: NaN equals itself, and `-0.0` isn't `0.0`. JSON keeps the bits |
| `Bytes` | `runtime.Bytes` | A value over `byte[]`, equal by content |
| `Date`, `Time`, `Instant` | `LocalDate`, `LocalTime`, `java.time.Instant` | Held to Lean's ranges and text |
| `Duration` | `runtime.Duration` | A `BigInteger` of nanoseconds, since Lean's has no bound. `toJava` and `of` convert |
| `Uuid` | `java.util.UUID` | Ordered by its text |
| `Uri` | `runtime.Uri` | A record of the text as it was written |
| `Json` | `runtime.Json` | Read and written as Lean reads and writes JSON |
| `List T`, `Set T`, `Map K V` | `List<T>`, `Set<T>`, `Map<K, V>` | Unmodifiable, in Lean's order |
| `T?` | `Optional<T>` | |
| A record | A Java `record` | |
| A union | A `sealed interface`, and a `record` for each case | A case's record has `value()`, when it carries something, and `tag()`. A union of one case is that case's record |

Two cases with one name and one payload are one record, which implements each union it is a case of. Two with one
name and different payloads are two records, the second with a number.

`upper` and `lower` change only `a` to `z`. The package never calls `toUpperCase`, `toLowerCase` or
`stripTrailingZeros`.

A `BigDecimal` has at most 2,147,483,647 places, and fewer when its digits are many. Past that, `divide` and
`float.to_decimal` have no answer, and `round` throws `ArithmeticException`: Lean's number is one no machine holds.

## Run a flow

`<Flow>.run(input)` follows the graph until the run rests, and gives a `Rest`: `Ended`, `HandedOff`, `NoEdge`,
`Waiting`, `Unanswered` or `UnansweredCall`. `Codec.restJson` writes one as `flow run` prints it.

A flow with an effect or relation node has a nested interface, `Supplied`, with a method for each such node. Each
gives an `Optional` of the node's output, and an empty one is no answer. `run(input, supplied)` takes one.
`run(input)` uses the body files. A run throws `ContractBroken` when an answer isn't of the node's type or breaks its
`ensures`.

A flow that calls a provided interface takes a `Provided`: a plain Java interface with a method for each.
`run(input)` uses `new Standard()`. To answer an interface another way, extend `Standard` or implement `Provided`,
and pass it to `run`. A method throws `NoAnswer` where it has no answer, and the run rests at the node that asked.

| Interface | `Standard` answers with |
|---|---|
| `regex.matches`, `regex.replace` | `java.util.regex` |
| `float.add`, `sub`, `mul`, `div`, `sqrt` | `double` arithmetic and `Math.sqrt` |
| `float.of_decimal`, `float.to_decimal` | `BigDecimal` |
| `hash.sha256` | `java.security.MessageDigest` |
| `compress.deflate`, `compress.inflate` | `java.util.zip`, as raw DEFLATE |
| `zone.to_local`, `zone.to_instant` | `java.time` |
| `locale.upper`, `locale.lower`, `locale.compare` | Nothing. They have no default |

`regex.replace` takes its replacement in Java's syntax: `$1` is the first group. Write a plain `$` as `\$` and a
plain `\` as `\\`. A replacement Java can't read has no answer. Python's library writes a group as `\1`, so one flow's
answers differ between a Python and a Java package.

`zone.to_local` and `zone.to_instant` take a named zone, such as `Europe/Stockholm`, or an offset, such as `+02:00`.
Python's library takes only a named zone.

Nothing is proved of a default. `ProvidedTest` holds each to its interface's type and contract, and `hash.sha256` to
digests Lean computes.

## What a reader may edit

Edit only the body files under `bodies/`. `flow emit --out` keeps a body file that is there, and writes every other
file again. An unwritten body throws `UnsupportedOperationException`, with the message `<node> of <flow> has no body
yet`, and a run that reaches it throws the same. A body that is written returns `Optional.empty()` when it has no
answer, and the run rests `Unanswered` at its node. The package's tests pass with no body written: they answer from
the fixtures, and `BodiesTest` skips an unwritten body. It holds a written body to its node's types and `ensures`.

`flow-directions.json` lists each body with the binding's directions for it, and each interface with no default.

Never edit another file of a package. Change the flow or the binding, and emit again.

## Change the generator

- The runtime is real Java in `Emit/Java/runtime/`, and the tests' shared classes are in `Emit/Java/tests/`. Each is
  written in the package `flows.demo`, which an emit replaces with the binding's.
- The generator holds those files as text. Lake doesn't see a change to one, so `tools/emit_golden_java.sh` builds
  `Emit.Java.Package` again each time. `lake test` fails while the held text differs from a file.
- A scalar type is a row in `Emit/Java/Scalars.lean`. An operation is a row in `Emit/Java/Ops.lean`. A default is a
  row in `Emit/Java/Library.lean`. `Tests/JavaEmit.lean` fails when a scalar or an operation has none.
- After a change, run `./dev.sh lake test`, `tools/emit_golden_java.sh` and `tools/test_emitted_java.sh`.
