# Emit a flow as a Java library

`flow emit` writes a Java library when its binding's language is `flow-bind-java:java-21`. The generator is
`Emit/Java/`. The package is a Maven project for Java 21. The library depends on nothing but the JDK, and its tests
use JUnit 5. A binding that names a command or an API gets one as a layer over the library: a picocli command line, a
Spring Boot starter, or both.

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

A binding with no `interfaces` gets the library alone. An interface of the kind `command` needs the profile's
`command` direction, and one of the kind `api` needs its `api` direction. A package with no interface is byte for byte
what it was before Java had either.

`package` is a Java package of two segments or more, such as `flows.fadingecho`. Each segment is small letters and
digits, starts with a letter and is no word Java keeps. No segment is `bodies` or `runtime`: the package's own folders
have those names. The Maven `groupId` is all but the last segment, and the `artifactId` is the last.

| Direction | Slot | It decides |
|---|---|---|
| `flow-bind-java:java-21` | `language` | The package is written for Java 21 |
| `flow-bind-java:java-conventions` | `naming` | Classes are in capitalised words, methods and fields start small, constants are in capitals |
| `flow-bind-java:maven` | `layout` | `pom.xml`, `src/main/java`, `src/test/java`, and the fixtures in `src/test/resources/fixtures` |
| `flow-bind-java:junit-5` | `tests` | JUnit 5 through Maven Surefire. Each fixture is a dynamic test, named after its case |
| `flow-bind-java:picocli` | `command` | A command line built with picocli 4.7.7, in the package's `cli` |
| `flow-bind-java:spring-boot` | `api` | A Spring Boot starter built on Spring Boot 3.5.16 and Spring MVC, in the package's `api` |
| `flow-bind-java:standard-library` | `provides` | `Standard` answers the interface with the JDK's own library |
| `flow-bind-java:earlier-instant` | `provides`, for `zone.to_instant` | Where a local time comes twice, `Standard` gives the earlier instant. It is the default |
| `flow-bind-java:later-instant` | `provides`, for `zone.to_instant` | Where a local time comes twice, `Standard` gives the later instant |
| `flow-bind-java:standard-library-only`, `no-network`, `idempotent` | `body` | Nothing. Each is instructed: it is prose for whoever writes a body |

`flow-bind:supplied` leaves an interface with no default. `standard-library` is refused for `zone.to_instant`, which
takes one of the two directions of its own.

## What the package holds

| Path | Holds |
|---|---|
| `pom.xml` | The Maven project. The library's one dependency is JUnit, in the `test` scope. A command adds picocli. An API adds Spring Boot's parent, `spring-boot-starter-web`, and Spring's test support in the `test` scope |
| `src/main/java/<package>/<Flow>.java` | A class for each flow: a static method for each function node, and `run` |
| `src/main/java/<package>/<Type>.java` | A file for each record, case and union |
| `src/main/java/<package>/Codec.java` | A `Wire` for each type: from JSON and to JSON, as the flow language reads and writes it |
| `src/main/java/<package>/Exports.java` | The names the binding exports, each a static method |
| `src/main/java/<package>/Provided.java`, `Standard.java`, `Contracts.java` | The provided interfaces, their defaults, and their contracts as checks |
| `src/main/java/<package>/runtime/` | The classes every package holds: `Json`, `Wire`, `Ops`, `Scalars`, `Order`, `Bytes`, `Duration`, `Uri`, `Rest`, `Step`, `Case`, `ContractBroken`, `NoAnswer` |
| `src/main/java/<package>/bodies/<flow>/<Node>Body.java` | A body for each effect and relation node. Each is made once |
| `src/main/java/<package>/cli/` | With a command: `Cli`, with a class for each command, and `Invocation`, which every command shares |
| `src/main/java/<package>/api/` | With an API: the controller, the auto-configuration, the properties, a runner interface for each operation, and `Serving`, which every route shares |
| `src/main/resources/` | With an API: `application.yml`, the auto-configuration's listing under `META-INF/spring/`, and `<package path>/openapi.json` |
| `src/test/java/<package>/` | A test class for each flow, and `ReadsTest`, `ScalarsTest`, `ProvidedTest`, `BodiesTest`, `ExportsTest`, `Fixtures` and `Given` |
| `src/test/java/<package>/` | With a command: `CliTest`. With an API: `ApiTest`, `ApiRunnerTest`, `ApiPropertiesTest`, `ApiSuppliedTest` when a flow needs something supplied, and the application they start, `api/app/Application` |
| `src/test/resources/fixtures/` | The fixtures. Lean's evaluator computed every expected value in them. `cli/<command>.json` and `api/<package>.json` are the neutral command and API cases, the same ones a Python package has |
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

## The command

`cli/Cli.java` has a method for each command, named after it: `Cli.fadingEcho(stdin, stdout, stderr)` gives a picocli
`CommandLine`, and `execute(args)` runs it and gives the exit code. Nothing in the library or in a command ends the
process. Only `Cli.main` calls `System.exit`. With one command, `main` runs it. With several, the first argument names
the command.

Each field of the flow's input is a switch, named as in a Python package. A `Text` field takes text, a `Bool` field is
`--name` and `--no-name`, and any other field takes JSON. The binding's `content` field takes the words after the
switches, joined by a space, or standard input without its final newline. `--json` reads the whole input as JSON from
standard input and writes the result as JSON. `--input FILE` reads the whole input as JSON from a file. `--help`
writes the usage. There is no `--version` and no `-h`.

- A switch given twice keeps its last value.
- `--json`, `--help` and a `Bool` field's switch take no value: `--json=true` and `--loud=false` are exit 2.
- `--json` with words or with a field's switch is exit 2.
- A switch's value may start with a dash: `--delimiter -x` gives `-x`. Python's command refuses it.

| Exit code | Means |
|---|---|
| 0 | The run ended, or handed off at a node the binding calls quiet. A quiet handoff writes nothing |
| 1 | The run ended at an ending the binding's `fails` names |
| 2 | The arguments are wrong: picocli says how, with the usage, on standard error |
| 3 | The input isn't the flow's: not UTF-8, not JSON, a field missing or of the wrong type, or a contract broken |
| 4 | The run rests without ending. The rest is written as JSON |
| 5 | A node has no body yet. Standard error names the node |
| 141 | Whoever was reading the result stopped reading |

Run a command from a copy of the package:

```zsh
mvn -q -B compile dependency:build-classpath -Dmdep.outputFile=/tmp/classpath
java -cp "target/classes:$(cat /tmp/classpath)" flows.fadingecho.cli.Cli hello big world
```

It prints `hello big world`, `hello big` and `hello`, each on its own line, and exits 0. With `--json` and
`{"text":"a b"}` on standard input it prints `{"case":"Spoken","ended":"echo","value":{"lines":2,"text":"a b\na"}}`.

The command reads its arguments as text whatever the default locale is, and reads and writes its streams as UTF-8.
Under a locale whose encoding isn't UTF-8, such as `LANG=C`, Java can't read an argument that isn't ASCII, and gives
U+FFFD in its place. The command then exits 3 and says to give the text on standard input. Under UTF-8, U+FFFD in
an argument is text.

The command refuses JSON that holds a number of more than 100,000 digits, with exit 3, before it reads the number.
The library itself reads a number of any length, and the time it takes grows with the square of the length. A number
given as text, such as a `Decimal` in quotes, isn't bounded: only the flow's types say whether text is a number.
1,000,000 digits in quotes take about 15 seconds. [The API](#the-api) has the measurements.

## The API

The package is a Spring Boot starter. An application that has it on its class path gets the API with no code:
`<Name>AutoConfiguration` is listed in
`META-INF/spring/org.springframework.boot.autoconfigure.AutoConfiguration.imports`. `<Name>` is the package's last
segment, capitalised: `Fadingecho` for `flows.fadingecho`. The auto-configuration applies only to a servlet web
application. No plugin repackages the jar: the package stays a library.

| Bean | Is |
|---|---|
| `<Flow>Runner`, one for each operation | What runs the flow. The package's own calls the library's `run`. It gives way to an application's bean of the same type |
| `<Name>Controller` | A route for each operation, at the path the OpenAPI description gives it, and the description. It gives way to an application's bean of the same type |
| `<package>.api.paths` | Puts the base path before the controller's routes, and before no other controller's |

Each bean is named by its class in full. A class whose name would be one the starter's files import gains a number:
the package `flows.rest` has `RestController2`.

Two flow packages in one application each need a base path of their own, or all but one need `openapi` set to
`false`. Both serve `openapi.json` under their base path, and the default is the root for both. Otherwise the
application stops as it starts, and says which properties to set:

```text
flows.fadingecho and flows.order would both serve /openapi.json: set flows.fadingecho.base-path or
flows.order.base-path so that they differ, or set flows.fadingecho.openapi or flows.order.openapi to false
```

Two packages with the same last segment, such as `a.echo` and `b.echo`, read the same properties, under
`flows.echo`. Only one of them can serve its description, and both get the same base path. Two routes with the same
path stop the application with Spring's own message.

A flow with an effect or relation node takes its `Supplied` from the application: a bean of `<Flow>.Supplied`, or
`<Flow>.bodies()` when there is none. A flow that calls a provided interface takes a bean of `Provided`, or
`new Standard()` when there is none. A request that reaches a node with no body gets 501, and the reply names the
node.

A deployment sets two properties, under `flows.<the package's last segment>`. `application.yml` in the package holds
both with their defaults, and nothing else.

| Property | Default | Sets |
|---|---|---|
| `flows.fadingecho.base-path` | empty | The path before each route and before `openapi.json`. It is empty, or segments of letters, digits, `.`, `_`, `~` and `-`, each after a `/`. The application doesn't start with any other value. With a base path or a servlet context path, the description served gains `servers`, with the context path and then the base path |
| `flows.fadingecho.openapi` | `true` | Whether `GET <base path>/openapi.json` serves the description. When `false`, it is 404 |

Nothing the binding decides is a property: a route's path, a field's name and what an ending means are the flow's
and the binding's.

`application.yml` documents the defaults. It is at the root of the jar, where Spring Boot reads an application's own,
so an application's own `application.yml` shadows it. The defaults then come from `<Name>Properties`, which holds the
same ones.

The controller reads a request's bytes and gives them to the library's `Codec`, and `Codec` writes every reply. Jackson
is on the class path, because `spring-boot-starter-web` brings it, and it never reads or writes a value of a flow. The
package has no model classes for it. So a `Decimal` keeps its scale, an `Int` beyond 64 bits is exact, and a float is
written as the flow language writes it. The codec reads a lone surrogate, written in JSON as `\ud800`, as U+FFFD.
A query parameter whose bytes aren't UTF-8 is read with U+FFFD too, as Python reads it.

A route takes a POST. A body of `application/json` is the flow's input. Where the binding names a `content` field, a
body of `text/plain` fills it, less one final newline, and the query carries the other fields. A reply is JSON, or
plain text for an ending the binding's `plain` names when the `Accept` header asks for text, or names neither kind
and the request was text.

| Status | Means |
|---|---|
| 200 | The run ended |
| 202 | The run rests handed off or waiting. The rest is the body |
| 204 | The run handed off at a node the binding calls quiet. There is no body |
| 400 | The run ended at an ending the binding's `fails` names |
| 405 | The method is GET, HEAD, PUT, PATCH, DELETE or OPTIONS. `Allow` is `POST` |
| 415 | The content type isn't one the operation takes |
| 422 | The input isn't the flow's: not UTF-8, not JSON, a field missing or of the wrong type, a number of more than 4,300 digits or whose exponent has five digits or more, or a contract broken |
| 501 | A node has no body yet, or the run rests where nothing answers |

Serve the API from a copy of the package, with the application the tests start:

```zsh
mvn -q -B test-compile dependency:build-classpath -Dmdep.outputFile=/tmp/classpath
java -cp "target/classes:target/test-classes:$(cat /tmp/classpath)" \
  flows.fadingecho.api.app.Application --server.port=8099 &
curl -s -X POST http://127.0.0.1:8099/echo-text -H 'Content-Type: text/plain' -d 'a b c'
curl -s http://127.0.0.1:8099/openapi.json
```

The first `curl` prints `a b c`, `a b` and `a`, each on its own line. The second prints the description, which starts
with `x-generated` and the graph's digest. Add `--flows.fadingecho.base-path=/v1/echo` to serve both under
`/v1/echo`.

The package bounds neither the size of a body nor the time a run takes. The application and its servlet container
do: set Tomcat's and Spring's own limits. It refuses a number of more than 4,300 digits before it reads it, as
Python's API does.

**Set a body limit where a flow has an `Int` or a `Decimal` field.** The codec reads a long `Int` and any `Decimal`
from text in quotes, and the package can't tell that text from a `Text` field of digits, so it doesn't bound it. The
library reads it exactly, in time that grows with the square of its length. Measured in the Maven image, for one
request or one run of the command with one such field:

| Digits in quotes | Through the API | Through the command |
|---|---|---|
| 10,000 | 0.02 s | 0.2 s |
| 100,000 | 0.25 s | 0.6 s |
| 300,000 | 2 s | 2 to 3 s |
| 1,000,000 | 14 to 15 s | 14 to 15 s |

A body of one megabyte holds a worker for about 15 seconds, and the application reads a body of that size as it comes:
the request above was served with no setting changed. So a deployment that serves such a flow must refuse a body
above a size it chooses, in the proxy in front of the application or in a filter of the application's own. A limit
of 100 kilobytes keeps a request to about a quarter of a second.

These requests get the application's own replies, not the package's:

| Request | Reply |
|---|---|
| TRACE | 405 from Tomcat, with its own `Allow` and no body |
| A method HTTP doesn't have | 405 from Spring, with `Allow` listing the methods the route answers |
| A path that matches no route, and a route's path with a `/` after it | 404, with Spring's body |
| A path with an encoded slash, `%2F` | 400, with Tomcat's page |
| A method other than GET on `openapi.json` | 405 from Spring |

A path parameter is ignored: `/echo-text;x=1` is the route `/echo-text`.

## How the layers differ from Python's

The fixtures are the same, and so are the exit codes, the statuses and the bodies of every case in them. These
differ:

| | Python | Java |
|---|---|---|
| Help | `-h` and `--help`, in argparse's words | `--help` alone, in picocli's words |
| A usage error's text | argparse's | picocli's. The exit code is 2 in both |
| A wrong-typed field in a request | 422, with Pydantic's entry for each field | 422, with one `value_error` entry that holds the codec's sentence |
| A plain reply's content type | `text/plain; charset=utf-8` | `text/plain;charset=UTF-8` |
| `/docs` | FastAPI serves a page | There is none. `openapi.json` is served |
| A wrong-typed field's `loc` | `["body", "<field>"]` | `["body"]`. The message names the field |
| A switch's value that starts with a dash | Exit 2 | The value |
| A number's digits | The API refuses more than 4,300. The command has no limit | The API refuses more than 4,300, and the command more than 100,000 |
| Two packages in one application | Each is mounted where the application says | Each needs its own `base-path`, or `openapi` set to `false` |
| A route's path with a `/` after it | 307 to the route | 404 |
| A path parameter, `;x=1` | 404 | Ignored |
| A path with `%2F` | 404, or 307 at the end of a route | 400, with Tomcat's page |
| A path with no route | 404, `{"detail":"Not Found"}` | 404, with Spring's body |
| TRACE, and a method HTTP doesn't have | 405, `Allow: POST` | 405, from Tomcat or Spring, with their `Allow` |
| The description's path and where the routes are | Decided when the application is built | `base-path` and `openapi`, set by a deployment |
| The version in the description | `0.0.0+<digest>` | The same. `pom.xml` has `0.0.0-<digest>`, as Maven writes a version |

## What a reader may edit

Edit only the body files under `bodies/`. `flow emit --out` keeps a body file that is there, and writes every other
file again. An unwritten body throws `UnsupportedOperationException`, with the message `<node> of <flow> has no body
yet`, and a run that reaches it throws the same. A body that is written returns `Optional.empty()` when it has no
answer, and the run rests `Unanswered` at its node. The package's tests pass with no body written: they answer from
the fixtures, and `BodiesTest` skips an unwritten body. It holds a written body to its node's types and `ensures`.

The corpus check's package, `examples/emitted/java/corpus-check`, has a command and an API and no body written. Its
command exits 5 and its API replies 501, each naming the node, and its tests hold both.

`flow-directions.json` lists each body with the binding's directions for it, and each interface with no default.

Never edit another file of a package. Change the flow or the binding, and emit again.

## How a body is judged

A binding may name examples for a node in `judgedBy`. The package then carries what `chth-ctx flow judge` runs, and
its manifest's `tests` gives each command. [The guide](emit-a-language.md#how-a-body-is-judged) has the contract.

| Step | Command | Does |
|---|---|---|
| `install` | `mvn -q -B test org.codehaus.mojo:exec-maven-plugin:3.6.3:help -Dtest=RuntimeTest -Dsurefire.failIfNoSpecifiedTests=false -Dmaven.compiler.failOnError=false -Dmaven.test.failure.ignore=true` | Fetches the dependencies and every plugin the other steps use. It runs one test of the runtime and loads the exec plugin. A body that doesn't compile and a test that fails don't fail it: they are the gate's to find. With no network it exits 1 |
| `tests` | `mvn -q -B test` | The gate. It passes on a body that isn't written |
| `examples` | `mvn -q -B test-compile org.codehaus.mojo:exec-maven-plugin:3.6.3:java -Dexec.classpathScope=test` | Runs `judge/ExamplesCheck`, which the pom names in `exec.mainClass`. Maven's `test` never runs it |
| `mutation` | The examples command with `-Dexec.args=mutation` | Breaks each judged body, and runs the examples on each break. Only with the direction `flow-bind-java:compiler-tree-mutation` |

Every Java package's manifest has `install` and `tests`. The rest, the classes under `src/test/java/<package>/judge/`,
the pom's `exec.mainClass` and the examples under `src/test/resources/fixtures/examples/` are only in a package
whose binding names examples.

`ExamplesCheck` gives each example's `in` to the body through `Codec`, writes the output with `Codec`, and holds its
JSON text to the text of the example's `out`. A body that returns an empty `Optional` gives `null`. A body that
throws fails its example, and the rest still run. It prints the result as the last line of standard output and ends
the process there, so Maven prints nothing after it. `judge/ExamplesTest` holds the comparison to what Python's codec
writes: a record's fields in another order are the same output, a `Decimal` of `1.10` is not `1.1`, and a field that
is `null` is not a field that is absent.

The mutation reads a body with the JDK's own compiler tree API, so nothing is installed for it but the exec plugin.
Each break is one change: a comparison turned round, `&&` and `||` swapped, an arithmetic sign changed, a whole
number raised by one, a `boolean` or a string changed, a condition made its opposite, or a return made `null`. A
break is written and compiled in a temporary folder outside the package, and the examples run on it in a process of
their own, for 30 seconds at most. A break that doesn't compile is counted and hasn't survived: `return null` in a
method that returns an `int` is one. On the corpus check's body it makes 25 breaks in about 10 seconds.

`examples/bodies/java/CheckClaimBody.java` is a body that passes the examples in
`examples/examples/check-claim.json`. Try the judge on a copy of the package, never on the checked-in one:

```zsh
cp -R examples/emitted/java/corpus-check /tmp/corpus-check
cp examples/bodies/java/CheckClaimBody.java /tmp/corpus-check/src/main/java/flows/corpuscheck/bodies/checkitem/
chth-ctx flow judge /tmp/corpus-check
```

It prints `"verdict": "accepted"`, with 8 of 8 examples passed and no survivor of 25 breaks. Without the second
line the stub fails 8 of 8 and the verdict is `refused`, while the gate passes.

## Change the generator

- The runtime is real Java in `Emit/Java/runtime/`, and the tests' shared classes are in `Emit/Java/tests/`. Each is
  written in the package `flows.demo`, which an emit replaces with the binding's.
- `Emit/Java/cli/Invocation.java` and `Emit/Java/api/Serving.java` are real Java too, held by `Emit/Java/Cli.lean` and
  `Emit/Java/Api.lean`. `Tests/JavaCli.lean` and `Tests/JavaApi.lean` hold the layers.
- `Emit/Java/tests/cli/InvocationTest.java` and `Emit/Java/tests/api/ServingTest.java` test those two files in each
  package, with a command and an operation of their own. A change to what every command or every route does needs a
  test there. `CliTest` and `ApiTest` hold what the binding decides. A command or an API with no case has no test of
  cases: where its flow has a node with no transform, a test holds it to the library with no body written.
- Each fixture file of a command and of an API has `refusals`, which every language's layer is held to. `CliTest` and
  `ApiTest` read them, and fail on a file that has none.
- `Emit/Java/tests/judge/` holds the examples check, the mutation and their tests, as real Java too, held by
  `Emit/Java/Judge.lean`. `Tests/Judge.lean` holds what a package carries for a judge.
- The generator holds those files as text. Lake doesn't see a change to one, so `tools/emit_golden_java.sh` builds
  `Emit.Java.Package`, `Emit.Java.Cli`, `Emit.Java.Api` and `Emit.Java.Judge` again each time. `lake test` fails while the held text differs from a file.
- A scalar type is a row in `Emit/Java/Scalars.lean`. An operation is a row in `Emit/Java/Ops.lean`. A default is a
  row in `Emit/Java/Library.lean`. `Tests/JavaEmit.lean` fails when a scalar or an operation has none.
- After a change, run `./dev.sh lake test`, `tools/emit_golden_java.sh` and `tools/test_emitted_java.sh`.
