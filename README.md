# chthonios-context-flow-server

The flow language and its checker, for [Chthonios](https://github.com/craigparra/chthonios).
A flow is a program written as a graph: each node is a function with a strict input and output, and each edge is a
rule that says when to go on. This repository defines what a flow means, in Lean 4, and checks one.

It holds two things:

- **The Lean program `flow`,** which checks, proves, runs, steps and judges flows in a file. It is the only thing that
  reads the flow language.
- **The flow service,** in `service/`, which does the same for flows stored in Chthonios. See [The service](#the-service).

## Build and run

You need Docker. Lean itself isn't needed on your machine.

```bash
docker build -t chthonios/context-flow-server:local .
docker run --rm chthonios/context-flow-server:local
```

The build compiles the program, runs its tests, checks that no theorem leans on an unproved step, and runs the
service's tests against the program. It stops if any of these fails. The second command prints the usage.

The image holds the program and the compiled library that proofs are checked against: the 881 modules of Lean and of
this repository that the flow language's meaning is built from, about 530 MB. It holds no Lean compiler. `LEAN_SYSROOT`
says where the library is, and `flow library` lists its modules.

## Check a flow

```bash
docker run --rm chthonios/context-flow-server:local check /examples/corpus-check.json
```

The image carries the example, [examples/corpus-check.json](examples/corpus-check.json): the corpus check written as
two flows. The command prints, for each flow in the file:

```text
flow check-item: sound
  proved   ensures route-item: for every in, with out the transform's output: out == in
           by flow_auto

flow corpus-check: sound
  proved   gather check-completion: for every in where no place of in.results is none: the output isn't Wait
           by flow_auto
  proved   guards summarise-check: for every out of case Summary: exactly one of (0 < out.passed + out.failed), (out.passed + out.failed <= 0)
           by flow_auto
```

A flow is one of three things:

| Status | Meaning |
|---|---|
| `unsound` | The structure has a fault, or an obligation has a counterexample. Don't run it |
| `open` | The structure is right, and the theorems below hold of it. Some obligation is neither proved nor refuted |
| `sound` | The structure is right and every obligation is proved |

The lines under a flow are:

- **`fault`**: something the structure gets wrong, such as a bind of the wrong type or a cycle with no bound.
- **`refuted`**: an obligation with a counterexample, printed as the node's input and output.
- **`open`**: an obligation that held for every value tried and that nothing proved. The line says how many values,
  and whether the search stopped at its cap of 10,000. Each stored proof that was tried and failed is listed with
  the first line of Lean's reason.
- **`proved`**: an obligation that holds for every value, with how it was shown. See
  [Prove an obligation](#prove-an-obligation).
- **`note`**: a node that can't be reached from the start, an edge whose guard is proved never to hold, or a stored
  proof that wasn't used.

There are three kinds of obligation:

| Kind | What must hold |
|---|---|
| `guards` | Every output of a case is accepted by exactly one of the edges that leave on it |
| `gather` | A gathering node doesn't answer `Wait` once every place is filled |
| `ensures` | A function node's transform keeps the node's `ensures` |

The search trusts two things it can't check. An `effect` or `relation` node may give any output of its type that
meets its `ensures`: [`judge`](#judge-an-output) is what holds real code to that. And a `flow` node
may give any output of its type, so it takes no `ensures` of its own.

`--bound N` sets how large the values tried are, and defaults to 3. `--json` prints the same as JSON, where each
obligation also has `lean`, its statement as Lean prints it. `--no-prove` stops after the search. The command exits
with 0, with 1 if any flow is unsound, and with 2 if the file can't be read.

To see a refutation, check one of the broken flows in [examples/broken/](examples/broken/):

```bash
docker run --rm chthonios/context-flow-server:local check /examples/broken/guards-gap.json
```

To check a file of your own, mount its folder:

```bash
docker run --rm -v "$PWD:/work" chthonios/context-flow-server:local check /work/my-flow.json
```

## Types

Every type can be in a node's `in` and `out`, read from JSON and written to it, checked, and compared with `==`.

| Type | Written | In JSON | Worth knowing |
|---|---|---|---|
| Boolean | `Bool` | `true`, `false` | |
| Integer | `Int` | A number. Text, such as `"9007199254740993"`, when it is beyond 2^53 either way | Unbounded. Within 2^53 it must be a number, so each value has one form |
| Sized integer | `Int8`, `Int16`, `Int32`, `Int64`, `UInt8`, `UInt16`, `UInt32`, `UInt64` | As `Int` | An `Int` within the range. A number outside it is refused when read. A number written in a transform is a sized integer where one is expected and it fits. Arithmetic and `<` are on `Int`: `to_int(x)` gives it, and `to_int8(i)` and its kin give an optional back |
| Decimal | `Decimal` | Text: `"12.50"` | Exact, with a scale it keeps: `12.50` has scale 2. Never a JSON number, which has no scale. `==` is of the value, scale and all, so `1.0 == 1.00` is false; `<=` and `<` are of the number |
| Float | `Float32`, `Float64` | A number, or `"NaN"`, `"Infinity"`, `"-Infinity"`, `"-0.0"` | Its bits. A number is rounded to the nearest float, and one too large is refused. Write negative zero as the text `"-0.0"`: the JSON number `-0.0` is read as `0`, because the JSON reader keeps no sign on a zero. `==` is of the bits: a NaN equals itself, and `0` isn't `-0.0`. `<` is the total order. There is no arithmetic |
| Text | `Text` | Text | Its unit is the Unicode code point |
| Bytes | `Bytes` | Base64 text, padded | |
| Date | `Date` | `"2026-12-23"` | A day from `0001-01-01` to `9999-12-31`, in the Gregorian calendar throughout |
| Time of day | `Time` | `"13:05:00.25"` | Nanoseconds from midnight. No leap second. Zeros at the end of a fraction aren't written |
| Instant | `Instant` | `"2026-12-23T13:05:00Z"` | Nanoseconds from 1970 in UTC. An offset is read and brought to UTC |
| Duration | `Duration` | `"PT90S"`, `"-PT0.5S"` | Nanoseconds. Hours, minutes and seconds are read. Seconds are written. No days, months or years, whose length varies |
| Identifier | `Uuid`, `Uri` | Text | Checked when read. A UUID is written in lower case. A URI has a scheme, and no ASCII space or control character |
| List | `List T` | An array | |
| Optional | `T?` | The value, or `null` | The union of `none` and `some` |
| Record | `{ a: T, b: U }` | An object | |
| Union | `\| A T \| B` | `{"tag": "A", "value": …}` | |
| Map | `Map K V` | An object when `K` is `Text`, `Uuid` or `Uri`. Otherwise an array of `{"key": …, "value": …}` | Its entries in the order of their keys, each key once. Read in any order. An array is written in order, and an object's names carry none. The same key twice is refused. `K` is `Int`, a sized integer, `Text`, `Date`, `Time`, `Instant`, `Duration`, `Uuid` or `Uri` |
| Set | `Set T` | An array | Its elements in order, each once. `T` as a map's key |
| Any JSON | `Json` | Itself | Kept as compact text with each object's names in order, so `==` ignores the order of names. `Opaque` is another name for it |
| Rounding | `Rounding` | `{"tag": "HalfEven"}` | The union `HalfEven`, `HalfUp`, `Down`, `Up`, `Floor`, `Ceiling`, for `round` and `divide` |

A value of a scalar type is written in a transform as the type and its JSON text: `Date "2026-12-23"`,
`Decimal "12.50"`, `Float64 "NaN"`, `Uuid "123e4567-e89b-12d3-a456-426614174000"`. Text that isn't a value of the type
is a fault, with its line and column.

A flow's own type may have one of these names, other than `Bool`, `Int`, `Text`, `List`, `Opaque`. Its own type is
then the one meant where a type is written. A literal, such as `Date "2026-12-23"`, is always of the built-in type. `Map` and `Set` are the built-in types wherever a type follows them.

The operators depend on the type of their left operand:

| Operator | Left operand | Right operand | Gives |
|---|---|---|---|
| `+`, `-`, `*` | `Int` | `Int` | `Int` |
| `+`, `-`, `*` | `Decimal` | `Decimal` | `Decimal`, exact. `+` and `-` keep the larger scale, `*` adds the scales |
| `+`, `-` | `Duration` | `Duration` | `Duration` |
| `*` | `Duration` | `Int` | `Duration` |
| `-` | `Instant` | `Instant` | `Duration` |
| `<`, `<=` | `Int`, `Decimal`, a float, `Date`, `Time`, `Instant`, `Duration` | The same type | `Bool` |
| `++` | `Text`, `Bytes`, `List T` | The same type | The same type |

An instant and a duration are added with `add_duration`, which gives an optional: the result may be outside the years
an instant covers.

[examples/order.json](examples/order.json) uses them. Its flow, `order-total`, takes an order with a `Uuid`, the
`Instant` it was placed, lines of a `Decimal` price and a `UInt16` quantity, and terms in days as a `UInt8`. It gives
the total at two places, rounded half to even, the `Date` it is due, and a `Map` of the units of each SKU. An order
with no lines is handed off.

```bash
docker run --rm chthonios/context-flow-server:local check /examples/order.json --proofs /examples/order.proofs.json
docker run --rm chthonios/context-flow-server:local run /examples/order.json order-total /examples/order-in.json
```

The first prints `flow order-total: sound`. The flow promises that the due date isn't before the day the order was
placed and that there are no more SKUs than lines, and [examples/order.proofs.json](examples/order.proofs.json) proves
it. The second ends with `"total": "17.52"`, `"due": "2027-01-23"` and 5 units of `pen` and 1 of `ink`: three lines
come to 17.525, and the order was placed at 23:30 two hours behind UTC, which is the next day.

## Operations

A transform, a guard, an `ensures`, a `bind` or an `each` can call these. A call is written `name(argument, …)`. Every operation gives a
value for every argument of its types: one that can fail gives an optional. So nothing in the language can fail, and
theorem 1 covers each operation.

A flow that calls none checks as it did before the operations were added.

The language has a version, `major.minor`, and this program reads 1.0. A minor adds to the language and changes
nothing a flow already says. A major may change what a flow means. A flow needn't say which it is written in. It
may, with `language 1` or `language 1.0` as the first line of its `types`, and a flow that names a later version is
refused: "language 1.1 is newer than this program. This program reads language 1.0".

Text is a sequence of Unicode code points, and every count and index is in code points, from 0.

| Operation | Gives | At the edges |
|---|---|---|
| `default(x: T?, d: T)` | `T`: what `x` holds, or `d` | |
| `size(t: Text)`, `size(b: Bytes)`, `size(m: Map K V)`, `size(s: Set T)` | `Int`: the number of code points, bytes, entries or elements | The length of a list is `length` |
| `split(t: Text, d: Text)` | `List Text`: the pieces between each `d`, left to right | Two `d` together, or one at either end, give an empty piece. Never an empty list: `split("", d)` is `[""]`. An empty `d` gives `[t]` |
| `join(l: List Text, d: Text)` | `Text`: the pieces with `d` between them | `join(split(t, d), d) == t`, for every `t` and `d` |
| `trim(t: Text)` | `Text` without spaces, tabs, carriage returns and newlines at either end | No other white space is removed |
| `contains(t: Text, part: Text)` | `Bool` | An empty `part` is in every text |
| `contains(l: List T, x: T)` | `Bool` | |
| `starts_with(t: Text, part: Text)` | `Bool` | |
| `ends_with(t: Text, part: Text)` | `Bool` | |
| `replace(t: Text, from: Text, to: Text)` | `Text` with every `from` replaced, left to right, without overlap | An empty `from` changes nothing |
| `slice(t: Text, from: Int, to: Int)`, `slice(b: Bytes, from: Int, to: Int)` | `Text` or `Bytes`: code points, or bytes, `from` up to, not including, `to` | Each index is brought into the text. Empty when `to <= from` |
| `index_of(t: Text, part: Text)` | `Int?`: where `part` first starts | `none` when it isn't there |
| `index_of(l: List T, x: T)` | `Int?`: where `x` first is | `none` when it isn't there |
| `chars(t: Text)` | `List Text`: one text for each code point | |
| `upper(t: Text)`, `lower(t: Text)` | `Text` | Only the letters `a` to `z` and `A` to `Z` change, so every language gives the same answer |
| `to_text(x)` | `Text`, from an `Int`, a `Bool`, a sized integer, a `Decimal`, a `Uuid`, a `Uri` or `Json`: `-42`, `true`, `12.50` | A decimal keeps its scale. JSON gives its compact text. A date, a time, an instant and a duration have `date_to_text` and its kin |
| `parse_int(t: Text)` | `Int?` | Digits `0` to `9` with an optional `-` before them, of any length. Anything else, a `+`, a space or no digits, is `none` |
| `get(l: List T, i: Int)` | `T?` | `none` outside the list |
| `get(j: Json, name: Text)` | `Json?`: the value of an object's name | `none` when the name isn't there, or `j` isn't an object. A name whose value is `null` gives `null` |
| `at(j: Json, i: Int)` | `Json?`: the element of an array, counted from 0 | `none` outside the array, or when `j` isn't an array |
| `as_text(j: Json)`, `as_bool(j: Json)` | `Text?`, `Bool?` | `none` when `j` is another kind of JSON |
| `as_int(j: Json)` | `Int?` | A whole number however it is written: `1.0` is 1. `none` for `1.5` |
| `as_list(j: Json)` | `(List Json)?` | `none` when `j` isn't an array |
| `to_json(t: Text)` | `Json?`: the JSON the text holds | `none` when the text isn't JSON |
| `zip(a: List A, b: List B)` | `List { first: A, second: B }` | As long as the shorter list |
| `first(l: List T)`, `last(l: List T)` | `T?` | `none` for an empty list |
| `take(l: List T, n: Int)`, `drop(l: List T, n: Int)` | `List T`: the first `n`, or the rest | `n` is brought into the list |
| `reverse(l: List T)` | `List T` | |
| `sort(l: List T)` | The list in order. `T` is `Int`, `Text`, or a scalar type other than `Bytes` | Text is ordered by code point, a decimal by its number, a float by its total order: `-0.0` before `0`, `NaN` last. Equal elements keep their order |
| `sort_by(l, x => key)` | `List T` in the order of each element's key, of a type `sort` takes | Equal keys keep their order |
| `range(from: Int, to: Int)` | `List Int`: `from` up to, not including, `to` | Empty when `to <= from` |
| `sum(l: List Int)` | `Int` | 0 for an empty list |
| `flatten(l: List List T)` | `List T` | |
| `distinct(l: List T)` | `List T` without later copies of an element | The first of each is kept |
| `div(a: Int, b: Int)` | `Int?`: `a` divided by `b`, rounded toward negative infinity | `none` when `b` is 0. `div(-7, 2)` is -4 |
| `mod(a: Int, b: Int)` | `Int?`: what `div` leaves, with the sign of `b` | `none` when `b` is 0. `mod(-7, 2)` is 1 |
| `abs(a: Int)` | `Int` | |
| `min(a: Int, b: Int)`, `max(a: Int, b: Int)` | `Int` | |
| `to_int8(i: Int)`, `to_int16(`, `to_int32(`, `to_int64(`, `to_uint8(`, `to_uint16(`, `to_uint32(`, `to_uint64(` | The sized integer, optional | `none` when `i` is outside the type's range |
| `to_int(x)` | `Int`, from any sized integer | |
| `add_days(d: Date, n: Int)` | `Date?`: the date `n` days later, or earlier when `n` is negative | `none` outside years 1 to 9999 |
| `days_between(a: Date, b: Date)` | `Int`: the days from `a` to `b` | Negative when `b` is the earlier |
| `year(d: Date)`, `month(d: Date)`, `day(d: Date)` | `Int` | The proleptic Gregorian calendar |
| `weekday(d: Date)` | `Int`: 1 for Monday to 7 for Sunday | |
| `hour(t: Time)`, `minute(t: Time)`, `second(t: Time)`, `nanosecond(t: Time)` | `Int` | `nanosecond` is the fraction of the second, 0 to 999,999,999 |
| `date_of(i: Instant)`, `time_of(i: Instant)` | The `Date` and the `Time` of the instant, in UTC | |
| `instant(d: Date, t: Time)` | `Instant`: that time on that date, in UTC | `instant(date_of(i), time_of(i)) == i` |
| `add_duration(i: Instant, d: Duration)` | `Instant?` | `none` outside years 1 to 9999. There is no `Instant + Duration` |
| `seconds(n: Int)`, `nanoseconds(n: Int)` | `Duration` | |
| `to_seconds(d: Duration)` | `Int`: whole seconds, rounded toward negative infinity | `to_seconds` of -1.5 seconds is -2 |
| `to_nanoseconds(d: Duration)` | `Int` | |
| `parse_date(t: Text)` | `Date?`, from `2026-12-23` | `none` for a day the month doesn't have, or a year outside 1 to 9999 |
| `parse_time(t: Text)` | `Time?`, from `13:05:00` or `13:05:00.5` | One to nine digits of fraction. No `24:00:00`, and no leap second |
| `parse_instant(t: Text)` | `Instant?`, from `2026-12-23T13:05:00Z` | An offset, `+02:00`, is read and brought to UTC. `none` without `Z` or an offset |
| `parse_duration(t: Text)` | `Duration?`, from `PT90S`, `PT1M30S`, `PT1H`, `-PT0.5S` | Hours, minutes and seconds only: a day isn't a fixed length |
| `date_to_text(d: Date)`, `time_to_text(t: Time)`, `instant_to_text(i: Instant)`, `duration_to_text(d: Duration)` | `Text`, as JSON holds it | A fraction is written only when it isn't zero, without zeros at its end. A duration is written in seconds |
| `lookup(m: Map K V, k: K)` | `V?`: the value at `k` | `none` when `k` isn't a key. `get` is for a list, by index |
| `has_key(m: Map K V, k: K)` | `Bool` | |
| `put(m: Map K V, k: K, v: V)` | `Map K V` with `v` at `k` | A key that is there has its value replaced |
| `remove(m: Map K V, k: K)`, `remove(s: Set T, x: T)` | The map without the key, or the set without the element | Unchanged when it isn't there |
| `keys(m: Map K V)` | `List K`, in order | |
| `values(m: Map K V)` | `List V`, in the order of their keys | |
| `entries(m: Map K V)` | `List { key: K, value: V }`, in the order of their keys | |
| `to_map(l: List { key: K, value: V })` | `Map K V` | The last entry of a key is kept. `to_map([])` is the empty map, where a map is expected |
| `has(s: Set T, x: T)` | `Bool` | |
| `add(s: Set T, x: T)` | `Set T` with `x` | Unchanged when `x` is there |
| `union(a: Set T, b: Set T)`, `intersect(a: Set T, b: Set T)` | `Set T` | |
| `to_list(s: Set T)` | `List T`, in order | |
| `to_set(l: List T)` | `Set T`: one of each element, in order | `to_set([])` is the empty set, where a set is expected |
| `parse_uuid(t: Text)` | `Uuid?`, from the 8-4-4-4-12 form in either case | The value is lower case, so two UUIDs are `==` however they were written |
| `parse_uri(t: Text)` | `Uri?` | `none` without a scheme and a colon, or with a space or a control character. Nothing else is checked |
| `to_hex(b: Bytes)` | `Text`: two lower-case hex digits a byte | |
| `from_hex(t: Text)` | `Bytes?` | Either case is read. `none` for an odd length or a character that isn't a hex digit |
| `to_base64(b: Bytes)` | `Text`: the standard alphabet, with padding | |
| `from_base64(t: Text)` | `Bytes?` | Reads only what `to_base64` writes: `none` without the padding, or with bits left over |
| `round(d: Decimal, scale: Int, mode: Rounding)` | `Decimal` at `scale` places | A larger scale adds zeros. A negative `scale` is 0 |
| `divide(d: Decimal, e: Decimal, scale: Int, mode: Rounding)` | `Decimal?`: `d / e` at `scale` places | `none` when `e` is zero |
| `to_decimal(i: Int)` | `Decimal` at scale 0 | |
| `parse_decimal(t: Text)` | `Decimal?` | Reads only what `to_text` writes: no `+`, no exponent, no leading zero, a digit each side of the point, no negative zero |
| `scale(d: Decimal)` | `Int`: the number of places | |

`map`, `filter`, `all`, `any`, `fold` and `length` are as before. A name is a call only when a bracket follows it, so
`size` or `first` is still a name you can bind. An empty list written as `[]` needs a type from its surroundings,
as it does in `filter`.

An operation is a row in [Flow/Ops.lean](Flow/Ops.lean). The text operations are defined in
[Flow/Text.lean](Flow/Text.lean) on lists of code points.

## Provided interfaces

A **provided interface** is a function a flow uses and doesn't define: a pattern match, a hash, a conversion between
time zones. A flow calls one inside an expression, as `group.name(arguments)`:

```text
Labelled { key: to_hex(hash.sha256(in.data)), image: regex.matches("[.](png|jpg)$", in.name) }
```

It is **pure**: the same arguments always give the same answer. Something with an effect, such as a clock, a random
identifier or a network call, is a node of kind `effect` or `relation`, as before.

Lean doesn't know what a provided interface answers. It knows its signature and, where one is stated, its contract.
So `flow check` types every call, and [a proof](#prove-an-obligation) may use a contract and nothing else about the
answer.

A flow declares its own among its types, one to a declaration:

```text
provided [exact] group.name(param: Type, …): Type
  ensures expr
```

- The name is two words with a dot. Nothing else in the language is written `a.b(`, so a field is still a field.
- `ensures` is optional. It is the **contract**: a `Bool` over the parameters by name and the result as `out`. It
  may not call a provided interface.
- `exact` says that every language gives the same bytes, so a binding can be held to known answers.
- A name is declared once, and a flow may not declare a name of the standard set.

Every flow may call the **standard set** without declaring it:

| Interface | Gives | Exact |
|---|---|---|
| `regex.matches(pattern: Text, text: Text)` | `Bool` | |
| `regex.replace(pattern: Text, text: Text, replacement: Text)` | `Text` | |
| `float.add(a: Float64, b: Float64)` | `Float64` | Yes |
| `float.sub(a: Float64, b: Float64)` | `Float64` | Yes |
| `float.mul(a: Float64, b: Float64)` | `Float64` | Yes |
| `float.div(a: Float64, b: Float64)` | `Float64` | Yes |
| `float.sqrt(x: Float64)` | `Float64` | Yes |
| `float.of_decimal(d: Decimal)` | `Float64` | Yes |
| `float.to_decimal(x: Float64, scale: Int, mode: Rounding)` | `Decimal?` | Yes |
| `hash.sha256(data: Bytes)` | `Bytes`. Its contract is `size(out) == 32` | Yes |
| `zone.to_local(at: Instant, zone: Text)` | `{ date: Date, time: Time }?` | |
| `zone.to_instant(date: Date, time: Time, zone: Text)` | `Instant?` | |
| `locale.upper(text: Text, locale: Text)` | `Text` | |
| `locale.lower(text: Text, locale: Text)` | `Text` | |
| `locale.compare(a: Text, b: Text, locale: Text)` | `Int` | |
| `compress.deflate(data: Bytes)` | `Bytes` | |
| `compress.inflate(data: Bytes)` | `Bytes?` | Yes |

IEEE 754 fixes the float operations and conversions bit for bit, so they are exact. They are provided and not built
in because Lean has no proved model of them here. The standard set is the text in
[Flow/Provided.lean](Flow/Provided.lean).

What `flow check` does with an obligation whose expressions call a provided interface:

- **The search tries no value.** It can't evaluate the call, so the obligation is `open` with "calls a provided
  interface, so no value was tried". `flow_auto` and stored proofs are then tried as usual.
- **A proof is about every answer the interface could give.** The statement says: in every world that answers each
  call with a value of the result type, and keeps the contracts of the interfaces this obligation calls. So a proof
  may use the type of an answer (`World.fits_call`) and the contract (`World.meets_call`), and nothing else.
- **A contract is assumed, and never checked here.** A contract nothing can meet, such as `ensures false`, makes
  every obligation that calls its interface provable. So `flow check` lists each contract a flow's calls rest on,
  as a line of kind `assumed`, and each obligation in `check --json` has them under `assumes`. Read them as you
  would an axiom. A language binding's tests are what hold an implementation to its contract.
- **An example isn't held to an `ensures` that calls one.** `flow check` says so in a line of kind `unchecked`, and
  `flow run` doesn't use such an example as the node's answer.

```text
flow hashed: sound
  proved   ensures hash: for every in, with out the transform's output: match out { Done d => size(d.key) == 32 }
           by the proof key-is-32-bytes
  assumed  hash.sha256: size(out) == 32
```

The third example, [examples/label.json](examples/label.json), is one flow, `label-file`. It takes a file's name
and bytes, and labels it: `key` is the SHA-256 of the bytes in hex, and `image` says whether the name ends in `.png`
or `.jpg`. It promises that the key has 64 characters. That holds only because `hash.sha256` promises 32 bytes, so
the proof, in [examples/label.proofs.json](examples/label.proofs.json), uses the contract:

```bash
docker run --rm chthonios/context-flow-server:local check /examples/label.json --proofs /examples/label.proofs.json
```

```text
flow label-file: sound
  proved   ensures label: for every in, with out the transform's output: match out { Labelled l => size(l.key) == 64 }
           by the proof key-is-64-characters
  assumed  hash.sha256: size(out) == 32
```

A run needs what the two interfaces answer. Without them it names the first call it needs, and with
[examples/label-answers.json](examples/label-answers.json) it ends:

```bash
docker run --rm chthonios/context-flow-server:local run /examples/label.json label-file /examples/label-in.json
docker run --rm chthonios/context-flow-server:local run /examples/label.json label-file /examples/label-in.json \
  --answers /examples/label-answers.json
```

The first rests at `{"unanswered": "hash.sha256", "node": "label", "in": {"data": "YWJj"}}`. The second ends at
`Labelled`, with the key `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad` and `image` true.

## Prove an obligation

The search can't try every list or every number, so it leaves most obligations `open`. Lean then settles them, in
this order:

1. **Every value was tried.** The type has finitely many values and the search covered them.
2. **`flow_auto`.** A tactic that takes the typed values apart, evaluates the expressions and finishes with
   arithmetic and by cases. It is tried on every obligation the search leaves open.
3. **A stored proof.** Tactics that a person or a model wrote for one obligation.

A stored proof is the text that follows `by` in a Lean proof. A proofs file names each one:

```json
{ "proofs": [ { "name": "fade-says-each-word-once", "flow": "echo-words", "obligation": "ensures:fade",
                "lean": "flow_intro\n…" } ] }
```

The second example, [examples/fading-echo.json](examples/fading-echo.json), is two flows and needs three proofs.

- **`echo-text`** takes a text, a delimiter and a separator. It splits the text and runs `echo-words`. It promises
  that joining the pieces gives the text back, so no delimiter is lost: two together stay two.
- **`echo-words`** takes the pieces, where an empty piece isn't a word. It says the text, then the text up to each
  earlier word, until one word is left. It promises one line for each word.

```bash
docker run --rm chthonios/context-flow-server:local run /examples/fading-echo.json echo-text /examples/echo-text-in.json
```

The input is `{"text": "one  two three"}`, with two spaces after `one`, and the run ends with `one  two three`,
`one  two` and `one` on three lines.

`echo-words` folds over a list, which `flow_auto` can't see through, so each of its `ensures` has a proof with an
invariant of the fold. `echo-text`'s follows from the theorem that `join` undoes `split`. The proofs are in
[examples/fading-echo.proofs.json](examples/fading-echo.proofs.json):

```bash
docker run --rm chthonios/context-flow-server:local check /examples/fading-echo.json \
  --proofs /examples/fading-echo.proofs.json
```

```text
flow echo-words: sound
  proved   guards fade: for every out of case Echoed: exactly one of (0 < length(out.lines)), (length(out.lines) <= 0)
           by flow_auto
  proved   ensures fade: for every in, with out the transform's output: match out { Echoed e => length(e.lines) == length(filter(in.words, w => 0 < size(w))) }
           by the proof fade-says-each-word-once
  proved   ensures join: for every in, with out the transform's output: match out { Spoken s => s.lines == length(in.lines) }
           by the proof join-counts-its-lines

flow echo-text: sound
  proved   ensures split-text: for every in, with out the transform's output: match out { Pieces p => join(p.words, p.joiner) == in.text }
           by the proof join-undoes-split
```

Without `--proofs` the three `ensures` are `open`.

The fourth example, [examples/loan-approval.json](examples/loan-approval.json), decides a loan by an invented policy. It
declines an application with every rule it breaks, approves one that breaks none up to 50,000, and hands a larger one
to a credit officer. It promises that an approval meets the policy, that a refusal names exactly the rules broken, and
that every eligible loan goes exactly one way. Its proofs are in
[examples/loan-approval.proofs.json](examples/loan-approval.proofs.json):

```bash
docker run --rm chthonios/context-flow-server:local check /examples/loan-approval.json \
  --proofs /examples/loan-approval.proofs.json
docker run --rm chthonios/context-flow-server:local run /examples/loan-approval.json loan-approval \
  /examples/loan-approval-in.json
```

To write a proof, print what it must prove, then try your tactics until they pass:

```bash
docker run --rm chthonios/context-flow-server:local goal /examples/fading-echo.json echo-words ensures:fade
docker run --rm -v "$PWD:/work" chthonios/context-flow-server:local \
  prove /examples/fading-echo.json echo-words ensures:fade /work/my-tactics.lean
```

`prove` prints `{"ok": true, …}` or `{"ok": false, "reason": …}` with Lean's error, which shows the goal that is left.
An obligation's name is its `id` in `check --json`. `never:<edge>` names the claim that an edge's guard never holds:
a proof of it marks the edge as never taken.

The tactics and lemmas a proof can use are in [Flow/Proofs/](Flow/Proofs/):

| Name | What it does |
|---|---|
| `flow_intro` | Unfolds the statement, introduces the input and output, and takes each typed value apart: a record into its fields, a Bool, Int or Text into its Lean value, a list into its elements. Name what it introduces with `rename_i` |
| `flow_eval`, `flow_eval at h` | Evaluates the flow language's expressions as far as the values allow |
| `flow_auto` | Both, then arithmetic and cases |
| `eval_tag_some` | From "the transform gave this case", the payload's value |
| `eval_fold_invariant` | A property of a `fold`, from one that holds at the start and that each step keeps |
| `eval_ite_true`, `eval_ite_false`, `eval_record_some`, `evalFields_cons_some`, `eval_call_some`, `evalList_cons_some` | One step of an `if`, a record or a call, so that a proof can take a transform apart without evaluating all of it |
| `hasType_scalar`, `Scalar.holds_bounds`, `Scalar.holds_int`, `Scalar.holds_decimal` and their kin | What a value of a scalar type is: a number within its bounds, a decimal, text that passed its test |
| `hasType_map`, `hasType_set`, `ascending_iff`, `insertK_asc`, `length_insertK` | A map as its entries in order, and that `put` and `add` keep the order and add at most one |
| `Decimal.le_at`, `Decimal.lt_at`, `Decimal.at_add`, `Decimal.at_sub`, `Decimal.lt_eq_not_le` | Decimals of different scales as whole numbers at one scale, so that `omega` can finish, and that `<` and `<=` leave no gap |
| `Calendar.dateOf_holds` | That the day of an instant is a date |
| `eval_provided_some` | One step of a call of a provided interface: its arguments' values, and that the world answered |
| `World.fits_call`, `World.fits_answer` | That the world answers a call with a value of the result type, and that an answer it gave has that type |
| `World.meets_call` | What a contract says of an answer, from the hypothesis that the world keeps the contract |
| `allHave_mem`, `hasType_text`, `hasType_union`, `hasType_opt` and their kin | What a typed value is |
| `filterVals_eq` | What a `filter` keeps, from a Lean test that agrees with the flow's on every element |
| `Text.join_split`, `Text.length_split_pos` | That `join` undoes `split`, and that `split` gives at least one piece |
| `length_takeL`, `length_dropL`, `length_sortL`, `length_distinctL`, `length_filterVals` | The lengths of what the list operations give |
| `Bytes.size_toHex` | That hex has two characters for each byte |

### What makes a proof count

- **The program states what is proved.** It builds the statement from the stored flow, as
  `Goal.Holds goal assumes`. The proof supplies only tactics, so it can't choose its statement. `Goal.Holds` is
  defined with `eval`, the evaluator that runs a flow.
- **The statement is about every world.** `Goal.Holds goal assumes` says that the goal holds in every world that
  fits, `World.Fits`, and keeps each contract in `assumes`, `World.Meets`. The program takes `assumes` from the
  declarations of the interfaces the obligation calls. A proof can't pick the world, add a contract, or say what an
  interface answers. For a flow that calls no provided interface, `assumes` is empty and the world changes nothing.
- **Lean's kernel checks it.** Whatever the tactics produce is replayed through the kernel, starting from the
  library as it was built. A tactic can't talk the kernel round.
- **Only the three standard axioms.** A proof that rests on `sorry`, on a new axiom or on the compiler is refused.
  The program reads every lemma the proof uses or makes, to its end, so a `sorry` put inside a lemma is found too.
- **A change to the flow is a change to the statement.** A proof is checked again on every check, against the flow
  as it is now. One that no longer fits stops counting, and the obligation is `open` again with Lean's reason.
- **A proof never makes a flow unsound.** One that fails is listed, and the obligation stays `open`.

What is trusted: Lean's kernel, the definition of `eval` and `Goal.Holds`, the compiled code that reads a flow
and builds its goals, and every contract a check lists as `assumed`.

A proof is parsed as one term, so it can't hold a command such as `#eval`. The program also refuses the few things
inside a term that run code, read a file, lift a limit or wait: `run_tac`, `native_decide`, `decide +kernel`,
`include_str`, `set_option`, `open`, `sleep` and names under `Lean`, `IO` and `System`. The list is in
[Prove/Lint.lean](Prove/Lint.lean). It is a block list, so treat a proof from a stranger as you would any program
from one.

Each proof has a limit of 400,000 heartbeats and 60 seconds (`--heartbeats`, `--seconds`), and `flow_auto` one of
20,000 (`--auto-heartbeats`). A whole `flow check` has 200 seconds for proofs (`--total-seconds`): what is left
then stays `open`, and each proof not reached says it wasn't tried. These limits stop elaboration. They don't stop
Lean's kernel, which checks the result afterwards, so a proof can still make the kernel work for a long time or use
all the memory. The program then dies, and nothing is proved. Run it with a memory limit.

## Run a flow

```bash
docker run --rm chthonios/context-flow-server:local run /examples/corpus-check.json corpus-check /examples/input.json
```

This runs the flow `corpus-check` on the input and prints every node it visited and where the run came to rest, as
JSON. The effect nodes answer from the examples written on them. An example whose node's `ensures` calls a provided
interface isn't used, because nothing has held it to that `ensures`: give the node's answer and the interface's in
the answers file. To give other answers, pass
`--answers /examples/answers.json`: a JSON object from a node's name to a list of `{"in", "out"}`. Every answer must
be for a node that exists, be of its types and keep its `ensures`, or the command says which one isn't and exits
with 2. It also exits with 2, and runs nothing, when the file has a fault: check it first.

The same file gives what each provided interface answers. Its name maps to a list of answers, where `in` is an
object from each parameter's name to its argument:

```json
{ "hash.sha256": [ { "in": { "data": "YWJj" }, "out": "ungWv48Bz+pBQUDeXa4iI7ADYaOWF3qctBD/YfIAFa0=" } ] }
```

An answer must be of the interface's types and keep its contract. Two answers for the same arguments must agree. A
name that is both a node and an interface is refused, because its answers could be for either. A name such as
`check-item/check-claim` is the node of that flow alone, and its answers count before those of a plain name. Where two flows
declare one name with different signatures, an answer is read by each signature it fits.

A run that needs an answer it wasn't given rests there and says which:

```json
{ "unanswered": "hash.sha256", "node": "label", "in": { "data": "YWJj" } }
```

Add an answer with that `in` under that interface's name, and run again. The run names the first call it needs, so
each run goes one call further. With no `--answers`, no interface has an answer.

A run rests in one of these ways:

| Rest | Meaning |
|---|---|
| `ended` | A node gave a case that ends the run |
| `handedOff` | The run reached a handoff node, which a person or another system takes from here |
| `waiting` | A gathering node is waiting for places to be filled |
| `unanswered` | A node that isn't a function had no answer for its input. With `node` and `in`: a provided interface had no answer for a call that node needed |
| `noEdge` | No single edge accepted an output. A `guards` obligation that is proved rules this out |
| `broken`, `outOfFuel` | Never happen in a flow that passes the check. Theorem 3 proves it |

## Step a node

```bash
docker run --rm chthonios/context-flow-server:local \
  step /examples/corpus-check.json check-item route-item /examples/requests/route-item-in.json
```

This runs one `function` node on one input, and prints what it gives and where the run goes:

| Field | Holds |
|---|---|
| `output` | The node's output |
| `edge` | The edge taken, or `null` when the run rests here |
| `rest` | Where the run rests, as `run` prints it, or `null` when it goes on |
| `next` | Each node that starts next: its `flow`, its `node` and its `input` |

After an `each` edge, `next` has the start node of the `via` flow once for each element. The gathering node starts
when they finish, so it is in `next` only when the list is empty. A step doesn't know how often an edge was taken
before, so whoever steps a flow counts the uses of an edge that has a `bound`.

`--answers FILE` gives what the provided interfaces answer, as for `run`. A step that needs an answer it wasn't
given rests `unanswered`, with the call to add, and `next` is empty. `output` is `null` when the transform needed
it, and the node's output when a guard or a bind did.

## Judge an output

```bash
docker run --rm chthonios/context-flow-server:local \
  judge /examples/corpus-check.json corpus-check summarise-check \
  /examples/requests/summarise-check-in.json /examples/requests/summarise-check-out.json
```

This says whether the output is one that the node may give for the input: it has the node's type and keeps the
node's `ensures`. It prints `{"ok": true}`, or `{"ok": false, "reason": …}`. It doesn't compare the output with a
`function` node's transform: `step` gives that.

`--answers FILE` gives what the provided interfaces answer, as for `run`. When the node's `ensures` needs an answer
it wasn't given, nothing is judged: the command exits with 2 and prints the call to add.

Both commands exit with 0 when they have an answer, and with 2 when they refuse: the file has a fault, there is no
such flow or node, or the input isn't of the node's type. `step` refuses a node that isn't a `function`, and `judge`
refuses a handoff.

## Outline a flow

```bash
docker run --rm chthonios/context-flow-server:local outline /examples/loan-approval.json loan-approval
```

This prints what a player needs to draw the flow and build its forms, as one JSON object: `graph`, the digest that
`flow digest` prints; `flow`, its name; and `flows`, the flow and each it runs. A field with nothing to say is left out.

| In a flow | Holds |
|---|---|
| `start` | The start node |
| `nodes` | Each node's `name` and `kind`; the JSON Schema of its `in` and `out`; its `examples`; and its `ends`, `ensures`, the edge it `gathers` and the flow it `runs` |
| `edges` | Each edge's `name`, `from`, `case` and `to`; its `bound`, `otherwise` and `via`; and its `guard`, `bind` and `each` as they were written |
| `provided` | Each provided interface it may call: the schema of its parameters as `in`, of its result as `out`, and its `ensures` |

Each schema is whole, with no `$ref`. It is never stricter than what `run` accepts, so an input it takes can still be
refused. A `format` is a hint and not a test: the language's time `13:05:00` has no offset, which JSON Schema's `time`
asks for. A record's `x-order` lists its fields in the order they were declared.

## Trace a run

```bash
docker run --rm chthonios/context-flow-server:local trace /examples/corpus-check.json corpus-check /examples/input.json
```

This runs the flow as [`run`](#run-a-flow) does, and prints what a person needs to watch it. No example is used as an
answer, so give each with `--answers`. Theorem 7 says that the visits and where they rest are the run's.

| Field | Holds |
|---|---|
| `graph` | The digest that `flow digest` prints |
| `visits` | What `run` prints for each visit, and the fields below |
| `rest` | What `run` prints |
| `at` | The `id` of the visit the run rests at |
| `pending` | Each answer the run waits for |

| In a visit | Holds |
|---|---|
| `id` | Its place: `0`, `1` and so on. In the flow that visit `3` runs it is `3/0`, and in the run of element 2 of the edge that visit `3` took, `3#2/0`. A new answer elsewhere doesn't change it |
| `parent`, `element` | The visit that started the flow it is in, and which element that flow is run for, from 0 |
| `guards` | Each edge that leaves on the output's case, and whether its guard `holds`: `null` when the guard needs an answer |
| `bound` | For a bounded edge, the uses `left` before this one, and whether the run went to `otherwise` |
| `to` | The next node of the same run |

| In an entry of `pending` | Holds |
|---|---|
| `key` | The name to give its answer under |
| `flow`, `node`, `visits` | What waits. Two visits that ask one question are one entry |
| `interface` | The provided interface, when that is what is asked |
| `in`, `answer` | What it is asked, and the JSON Schema of the answer |
| `examples` | The outputs of the node's examples that have this `in` |
| `given` | The output you gave, when the node's `ensures` needs a call that has no answer |
| `for` | On that call: each node whose answer waits for it |

## Emit a flow as software

```bash
docker run --rm -v "$PWD:/w" chthonios/context-flow-server:local \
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
| `src/<package>/provided.py` | `Provided` and `Standard`, when a flow calls a [provided interface](#provided-interfaces) |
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
  SHA-256 of `flow-manifest.json`, which lists every file's. It is what [the `emit` verb](#the-service) replies.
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

### The binding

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

#### Examples of a body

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
| JavaScript | `flow-bind-js` | `parseArgs` of Node | Express, or Hono | [emit-js](docs/emit-js.md) | `examples/emitted/js/` | `tools/test_emitted_js.sh` |
| Java | `flow-bind-java` | picocli | A Spring Boot starter | [emit-java](docs/emit-java.md) | `examples/emitted/java/` | `tools/test_emitted_java.sh` |
| Rust | `flow-bind-rs` | clap | An axum router | [emit-rs](docs/emit-rs.md) | `examples/emitted/rs/` | `tools/test_emitted_rs.sh` |

Each runs its language's tools in the image that `tools/lang-images.env` names, so nothing is installed. Every
language reads the same fixtures, which Lean computed. [Emit a flow in another language](docs/emit-a-language.md) says
how one is added.

`flow directions` prints the rows, the interfaces each language's library answers, and the words of `supplied`.
`examples/bindings/rows.json` is that output, and `tools/test_directions.py` holds it to the vocabularies.

### An interface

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

### An API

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

### What each type becomes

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

### What each node and edge becomes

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

### What you supply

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

### What the fixtures hold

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

## Check flows stored in Chthonios

A flow is stored in a Chthonios server as `Flow`, `Node` and `Edge` resources of `flow.chthonios.org/v1`. Where each
edge leaves and arrives is said by two Statements, `flow:from` and `flow:to`, with the Flow as their context. The
context pack's [`flow` vocabulary](https://github.com/craigparra/chthonios-context/blob/main/flow/index.md) defines the kinds, and its schema refuses a
malformed resource when it is written.

```sh
tools/check-stored.sh http://127.0.0.1:18080/iac context-flows
```

The script reads the namespace, turns the resources into the file `flow check` reads, and checks it. It takes the
same options as `flow check`, after the namespace. It exits as `flow check` does, and with 3 when the stored graph
can't be read or is malformed: an edge has no `flow:to` Statement, a resource has a field that isn't one, or the
namespace holds no flows. It exits with 64 when it is called wrongly, and with Docker's own code, such as 125, when
the image is missing.

[`tools/flow_resources.py`](tools/flow_resources.py) is the exporter's command. The exporter itself is in the service's
package, [`resources.py`](service/flow_service/resources.py). It also reads a file:

```sh
python3 -m venv .venv && .venv/bin/pip install pyyaml
.venv/bin/python -I tools/flow_resources.py --file ../chthonios-context-praxes/corpus/flows.yaml > /tmp/corpus-flows.json
docker run --rm -v /tmp:/work chthonios/context-flow-server:local check /work/corpus-flows.json
```

The exporter only reshapes. It copies every text field as it is and never reads the flow language. It lists nodes and
edges by name, because a stored graph has no order of its own. `--flow NAME` exports that flow and every stored flow
it runs.

[`tools/flow_store.py`](tools/flow_store.py) goes the other way. It stores a flow file, and its proofs, in a namespace:

```sh
python3 -I tools/flow_store.py examples/fading-echo.json --namespace context-flows-echo \
  --proofs examples/fading-echo.proofs.json --apply http://127.0.0.1:18080/iac
```

Without `--apply` it prints the resources. The flows of a namespace share its names, so a node that two flows name must
be the same in both. `tools/flow_resources.py --proofs` prints the stored proofs as the file `flow check --proofs` reads.

The corpus praxis stores the corpus check this way, in `corpus/flows.yaml`. A test holds it equal to
[`examples/corpus-check.json`](examples/corpus-check.json), so change the two together:

```sh
.venv/bin/python -I -m unittest discover -s tools -p 'test_*.py'
```

## The service

The service runs beside a Chthonios server and is called only by it. [deploy/README.md](deploy/README.md) says how to
install it on the demo stack.

**It checks a flow when the flow or a proof of it changes.** Two seconds after the last write to a flow's resources,
Statements or `Proof`s, it checks every flow in that namespace and writes a `FlowCheck` named `<flow>-check` beside each. It writes one only when the
result differs from the stored one, and deletes the `FlowCheck` of a flow that is gone.

| Field of a `FlowCheck` | Holds |
|---|---|
| `status` | `sound`, `open` or `unsound`, as [above](#check-a-flow) |
| `graph` | The digest of the flow and the flows it runs, as exported: what `flow digest` prints, and what an emit of the same graph records. It is absent when they can't be exported |
| `faults` | Each fault's `subject` and `message`. A graph that can't be exported or loaded has one, whose subject is the flow. So has a check that didn't finish, because the program died or ran out of time: its `status` is `open`, and it has no obligations |
| `obligations`, `unreached` | What `flow check --json` prints. Each obligation has its statement in Lean, how it was proved, and why each stored proof of it failed. One that calls a provided interface has `assumes`: each contract its proof may use, as `interface` and `ensures` |
| `checks`, `computedBy` | The `Flow`, and the service's version with the time |

**A proof is a `Proof` resource in the flow's namespace.** It names the `Flow` it `proves`, the `obligation` by its id,
and the tactics in `lean`. Nothing is stored about whether it holds. At every check the service gives the program the
flow as it is now and the proofs stored for it, and the program checks each [as `flow prove` does](#what-makes-a-proof-count).
So a proof counts only while it proves the flow as stored: change the flow and the same `Proof` may stop counting, and
the `FlowCheck` says so. A proof that fails is listed under its obligation's `attempts` with the reason, and the
obligation stays open. A proof of an obligation that is already settled, or of one the flow doesn't have, is ignored,
and the service's log names it.

```sh
echo_ns='http://127.0.0.1:18080/iac/namespaces/context-flows-echo'
curl -s "$echo_ns/Proof?apiVersion=flow.chthonios.org/v1" | python3 -m json.tool | grep '"name"'
curl -s "$echo_ns/FlowCheck/echo-words-check?apiVersion=flow.chthonios.org/v1" | python3 -m json.tool
curl -s "$echo_ns/FlowCheck/echo-text-check?apiVersion=flow.chthonios.org/v1" | python3 -m json.tool
```

**It answers seven verbs on a stored `Flow`,** each through the Chthonios server:

```sh
flows=http://127.0.0.1:18080/iac/namespaces/context-flows/Flow
ask() { curl -s -X POST "$flows/$1/$2?apiVersion=flow.chthonios.org/v1" -H 'Content-Type: application/json' -d "$3"; }

ask corpus-check check '{}'
ask check-item step '{"node": "route-item", "input": {"tag": "Claim", "value": {"id": "claim-1"}}}'
ask corpus-check run '{"input": {"corpus": "handbook"}}'
ask corpus-check judge '{"node": "summarise-check", "input": {"name": "c1-final"}, "output": {"tag": "Summary", "value": {"passed": 2, "failed": 0}}}'
ask corpus-check emit '{"binding": "corpus-check-python"}'
ask corpus-check outline '{}'
ask corpus-check trace '{"input": {"corpus": "handbook"}}'
```

| Verb | Replies |
|---|---|
| `check` | The `FlowCheck`, checked now. It repairs a lost event |
| `step` | What [`flow step`](#step-a-node) prints. `answers` in the body does what `--answers` does |
| `run` | What [`flow run`](#run-a-flow) prints. `answers` in the body does what `--answers` does |
| `judge` | What [`flow judge`](#judge-an-output) prints. `answers` in the body does what `--answers` does |
| `emit` | What [`flow emit`](#emit-a-flow-as-software) prints without `--out`, and `record`, the name of the `FlowEmit` it kept. `binding` in the body is the name of a stored `Binding` in the flow's namespace. `allowOpen` does what `--allow-open` does |
| `outline` | What [`flow outline`](#outline-a-flow) prints |
| `trace` | What [`flow trace`](#trace-a-run) prints. `answers` in the body does what `--answers` does |

A verb is refused with a 400 and the reason when its body doesn't fit the verb's schema, when the flow has a fault, or when
the program refuses the request. A flow that isn't stored is a 404, and an `emit` that names a binding that isn't stored is a 400 that names it.

**A binding is stored beside its flow.** A `Binding` names its `Flow`, a `Profile` and the package, and both refer to
`Direction`s, as [the binding vocabularies](https://github.com/craigparra/chthonios-context/blob/main/flow-bind/index.md) say. For an emit the service reads
the `Binding`, the `Profile` it names, in the namespace the reference gives or the binding's own, and each `Direction`
from its vocabulary's namespace. It writes them as [the exported binding](#the-binding) and gives that to the program.
It resolves references and copies fields, and decides nothing: a direction that was changed on the server is exported
as it is stored, and the program refuses it if it no longer fits. A `Profile` or a `Direction` that isn't there is a
400 that names it. A binding's `interfaces` are copied too: each operation's `Flow` reference becomes the flow's
name, and its `content`, `plain`, `fails` and `quiet` are copied as they are stored. An interface or an operation with
a field the exporter doesn't copy is a 400 that names it. `service/flow_service/resources.py` has `binding_resources` and `direction_resources`, which write
an exported binding as the resources that store it.

**It keeps a record of each emit, and no files.** An emit passes the flow, the stored proofs of every flow in the
package, and the exported binding to the program, which checks the flow before it emits. The service writes a
`FlowEmit` named as the binding, in small letters, and replies with the files. The record holds a reference to the
binding, the `bindingDigest`, the `package`, the `graph`, the `output`, the `generator` and the `verdict`, each as the
program printed it. The service writes the record only when it differs from the stored one, and a refused emit keeps
none. A check of the namespace deletes the `FlowEmit` of a flow or a binding that is gone. The record's fields are in
[the vocabulary's page](https://github.com/craigparra/chthonios-context/blob/main/flow/index.md).

**It answers one verb on a stored `Binding`,** `check`:

```sh
curl -s -X POST 'http://127.0.0.1:18080/iac/namespaces/context-flows-echo/Binding/echo-python/check?apiVersion=flow-bind.chthonios.org/v1' \
  -H 'Content-Type: application/json' -d '{}'
```

It runs the emit and keeps neither the files nor a record. The reply is a 200 whether or not the binding can be
emitted:

| Field | Holds |
|---|---|
| `emits` | Whether the flow can be emitted with the binding as it stands. `allowOpen` in the body allows an open flow |
| `reasons` | Why not: what the program said, or the `Profile`, `Direction` or `Flow` that isn't there |
| `flow`, `record` | The flow the binding is of, and the name of the binding's `FlowEmit` |
| `bindingDigest`, `graph`, `output`, `generator`, `verdict` | What an emit would record now. They are absent when it can't be emitted |
| `current` | Whether the stored `FlowEmit` has that `graph`, `bindingDigest`, `output` and `generator` |

A write of a `Binding`, a `Profile` or a `Direction` starts no work: no Route passes one to the service. So `current`
is computed when it is asked for, and a profile that names a direction the generator lacks is found by `check`.

| To know | Do |
|---|---|
| Whether an emit is still what the flow and the binding give | Ask the `Binding` to `check`, and read `current` |
| Whether the flow has changed since it was emitted | Compare the `FlowEmit`'s `graph` with the `FlowCheck`'s `graph` |
| Whether a folder is that emit | Compare the SHA-256 of the folder's `flow-manifest.json` with the `FlowEmit`'s `output` |

[`chth-ctx flow emit`](https://github.com/craigparra/chthonios-context-agents/blob/main/docs/flow.md), in the toolkit, calls the verb and writes the folder:

```sh
chth-ctx flow emit echo-text --namespace context-flows-echo --binding echo-python \
  --base http://127.0.0.1:18080/iac --out /tmp/echo
```

## The theorems

Lean proves these things about the language, once, for every flow. They are in [Flow/Theorems/](Flow/Theorems/).
`./audit.sh` checks that none of them depends on an unproved step.

Each is about every **world**: what each provided interface answers. `World.Fits wd` says that the world answers
every call with a value of the call's result type. `World.fits_exists` proves that such a world exists, so a theorem
about every one of them isn't about nothing. It rests on `Ty.inhabited_sound`: the checker refuses a provided
interface whose result type has no value.

0. **A counterexample is one.** `refuted_not_holds`: when the search reports a counterexample to an obligation, the
   statement a proof would prove, `Goal.Holds goal []`, is false. So `refuted` is never wrong. The search looks only
   at an obligation that calls no provided interface, and `eval_calls_nil` proves that such an expression gives the
   same value in every world. `fails_refutes` is the same for one world.
1. **A well-typed expression always gives a value of its type.** `eval_sound`: in a world that fits, if
   `typeOf ctx expect e = .ok t` and the environment has the types `ctx` says, then `eval wd env e = some v` for
   some `v` with `HasType v t`.
   `hasType_iff` says that the checker's test for "this value has this type" is exactly `HasType`.
   `Op.sound` is the part for the [operations](#operations): a call whose arguments have the types the operation
   takes has a value of the type it gives.
2. **Every case goes somewhere, and every bind fits.** `checked_cases`: in a checked file, each case of each node
   either ends the run or has an edge. `checked_bind`: in a world that fits, on a plain edge, `bind` gives a value
   of the next node's input type, whatever well-typed output and input it is given.
3. **A checked flow comes to rest.** `exec_rests`: in a world that fits, in a checked file, a flow run from its
   start on an input of its type, with answers of the right types, and with the fuel `fuel flows f`, never rests at
   `outOfFuel`, never rests at `broken`, and never rests for want of a provided interface's answer. A run given a
   file of answers is in a world that answers only what the file holds, which doesn't fit, so such a run may rest
   `unanswered`. It still never rests at `broken` or takes a wrong edge for want of an answer: `flow run` names the
   call. That last part is tested and not proved. The proof also shows that a run that ends carries a value of the type the flow declares.
4. **The order of the branches doesn't matter.** `exec_places`: at an `each` edge, when the branches gather, each
   place holds what its own element's run gave, in the elements' order. No place depends on another element or on
   when its run finished. `exec_order`: for the same elements in another order, the branches gather exactly when
   they did before, and the places are the same places reordered.

5. **Proved guards leave no gap.** `exec_no_gap`: in a world that fits, in a checked file where every `guards`
   obligation holds in that world, a flow run from its start, with answers of the right types that keep each node's
   `ensures`, never rests at `noEdge`. `guards_of_holds` says that what `flow check` proves is enough: when each
   `guards` obligation holds as a proof proves it, the guards are proved in every world that fits and keeps each
   contract the flows declare.
   With theorem 3, such a run ends, is handed off, waits at a gathering node, or stops at an effect that gave no
   answer, and nothing else. `guards_of_claims` says that the `guards` obligations `flow check` lists are all there
   are: a case it lists none for has one edge with no guard.

   A value of a scalar type is one its test, `Scalar.holds`, accepts, and each operation is proved to give such a
   value: `to_int8` never gives a number outside `Int8`, and `add_days` never a day outside the calendar. A map's
   entries and a set's elements are in the order of their keys, each once, as part of having the type. `insertK_asc`
   in [Flow/Theorems/Keys.lean](Flow/Theorems/Keys.lean) proves that `put` and `add` keep that order, so two maps
   with the same entries are the same value.

6. **Joining what `split` gives, gives the text back.** `Text.join_split`: `join(split(t, d), d) == t` for every text
   and every delimiter. `Text.split_ne_nil`: `split` never gives an empty list.

7. **A trace is the run.** `trace_erase`: for every flow, input, world, answers and fuel, what `flow trace` works from,
   without the fields it adds, is what `flow run` works from: the same visits and the same rest. What each guard gave,
   the next node and what is pending are worked out from the visits, and are tested and not proved.

"Checked" means that `faultsOf` finds no fault in any flow of the file, which is what `flow check` reports.

These limits are worth knowing:

- **A contract is assumed.** Every theorem and every proof about a flow that calls a provided interface is about
  the worlds that keep its contract. Nothing here shows that an implementation does. A contract nothing can meet
  makes the obligations that rest on it provable, and theorem 5 then says nothing, because no world keeps it.
- The theorems changed their statements when provided interfaces were added, on 23 December 2026: each gained the
  world, and theorems 1, 2 (second part), 3 and 5 gained "in a world that fits". For a flow that calls no provided
  interface they say what they said before, by `eval_calls_nil`.
- Theorem 3 alone doesn't rule out `noEdge`. Whether exactly one guard accepts each output depends on what the
  guards say, so it is a `guards` obligation for each flow, and theorem 5 says what proving it buys.
- Theorem 5 takes the obligations as proved. `flow check` shows that by the search, by `flow_auto` or by a stored
  proof. No theorem says that the search's `proved`, every value tried, is right: that rests on the enumeration
  giving every value of a finite type, which is tested and not proved.
- Theorem 5 asks that an effect's answers keep its `ensures`. [`judge`](#judge-an-output) is what holds real code
  to that.
- Theorem 4 is about the places, not the whole run. The gathering node sees the places in order, so a transform that
  depends on that order can give a different answer. None of the list operations lets it reorder, but `fold` can
  tell orders apart.
- Theorem 4 holds because a node's answer depends only on its input. An effect whose answer depends on what ran
  before it, or on when, is outside what the language describes.
- Theorem 3's proof shows that a run that ends carries a value of the type the flow declares, but the statement of
  `exec_rests` doesn't say so.

## Work on it

`./dev.sh` runs a command in the build container with this folder mounted, and keeps the build cache between runs:

```bash
./dev.sh lake test
./dev.sh lake env .lake/build/bin/flow check examples/fading-echo.json --proofs examples/fading-echo.proofs.json
```

`lake env` tells the program where the compiled library is, which it needs to check a proof. Proofs that the tests
check when they are built are in `Tests/Proofs.lean`: write a new proof there first, where Lean shows each goal.

The service's tests run without Lean, apart from those that call the program, which run when the image is built:

```bash
python3.12 -m venv service/.venv && service/.venv/bin/pip install -e 'service[test]'
(cd service && .venv/bin/pytest)
```

Some of them use answers recorded from the program, in `service/tests/data/checks.json`. The image's build fails when
the program no longer gives them. After a change to what `flow check` prints, record them again with
`service/tests/record.py`, from an image that has the new program and hasn't run the tests:

```bash
docker build --target service -t chthonios/context-flow-server:untested .
docker run --rm --user "$(id -u):$(id -g)" -v "$PWD:/repo" -w /repo/service --entrypoint python \
  chthonios/context-flow-server:untested tests/record.py
```

That needs an image with the changed program. Build one that skips the service's tests with
`docker build --target service -t chthonios/context-flow-server:local .`

To use Lean directly, install [elan](https://github.com/leanprover/elan). It reads `lean-toolchain` and fetches the
right version, which is Lean 4.37.1.

```bash
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh
lake test
```

## Decisions

Recorded as they are made.

- The program depends on Lean's own library and nothing else.
- The types and values are mutual inductive types with their own list types, because Lean can't derive equality for
  a type nested inside `List`.
- A case of a union always carries a value. A bare case such as `Passed` carries the empty record.
- `T?` is the union of `none` and `some`. In JSON it is `null` or the value, and an absent field reads as `none`.
- A union value in JSON is `{"tag": "Judged", "value": {…}}`.
- `and`, `or`, `all` and `any` evaluate every part. Nothing in the language can fail, so it makes no difference.
- An `each` edge runs a separate flow, named by `via`, once for each element, and goes to its gathering node. Each
  place holds what that flow ended with, or `none` if it rested another way. The branches aren't a region of the
  same graph, as the design first had it. This is what makes theorem 4 simple and true.
- A cycle must contain an edge with a `bound` and an `otherwise`. The bound counts uses on one path of a run.
- The checker works out a rank for each node and each flow and then verifies it edge by edge, so the proof of
  theorem 3 needs only the verification, not the way the ranks were found.
- The checker's conditions are Boolean functions, and a fault is reported whenever one is false, even if no
  detailed message covers it. So "no faults" gives the proofs everything the conditions say.
- An obligation is a `Goal`: data taken from the flow. The search and the prover read the same one, and
  `Goal.Holds` says what it means.
- A provided interface is a call that carries its own signature, and evaluation takes the world: a function from
  an interface's name, signature and arguments to its answer. So purity needs no rule, the type checker needs no
  table, and "the world answers within every signature" is one statement that some world meets.
- A proof may assume only the contracts of the interfaces its obligation calls, not every contract the flow
  declares. So an obligation that calls nothing is stated, searched and proved exactly as before.
- `World.Fits` is a Lean class, so a theorem about every fitting world takes the fact without passing it by hand.
- A function node's goal gives a proof the type of the transform's output. The type check has already shown it
  (theorem 1), and a proof needs the output's shape.
- The prover is part of the `flow` program, which carries Lean's elaborator and kernel. A proof isn't written to a
  file and compiled, so nothing it holds is run as a command.
- `flow_auto` is tried before any stored proof, with a small limit, so that a stored proof that isn't needed is
  reported as unused.
- A fold's starting value needs a type from its surroundings when it holds an empty list. The fading echo's folds
  are therefore the payload of the case they give.
- A built-in operation is one kind of expression, a call, with the operations as rows of a table. Adding an
  operation adds a row and its part of `Op.sound`, and changes no other proof.
- Every operation is total. What other languages raise an error for, an index outside a list or text that isn't a
  number, gives `none`.
- Only operations that every target language can reproduce exactly are built in. So `upper` and `lower` change
  ASCII letters only, text is ordered by code point, and there is no operation that depends on a locale.
- `split` and `join` are defined on lists of code points by plain recursion, not by Lean's `String.splitOn`, so that
  `join_split` can be proved.
- `sort` is an insertion sort. It is stable by construction and simple to reason about. Generated code uses its
  language's own stable sort.
- The operations are part of language 1.0. Nothing read the language before them, so they needed no new version.
  The version is `major.minor`, with no patch: a fix to the program doesn't change the language. A flow needn't
  declare it, and one that names a later version is refused, so an earlier program never misreads a later flow.
- A scalar type is a row of `Scalar`: its test, its JSON both ways, and its samples. Its values are the values the
  language already had, a number or text, with the type's test. Only a decimal, a float and bytes have values of
  their own. So the theorems needed one new case, and an old flow's values are unchanged.
- Evaluation has no types. So an operation that means two things is told apart by the shape of its argument, as
  `size` and `slice` are, or has two names: `lookup` for a map and `get` for a list, `add_duration` for an instant,
  `date_to_text` and its kin where `to_text` of the number beneath would give digits.
- An operator is typed by its left operand. A flow written before the scalar types is typed exactly as it was.
- A sized integer has no arithmetic of its own. Each language wraps or traps differently on overflow, so a flow
  computes in `Int` and comes back through `to_int8` and its kin, which give an optional.
- A float has no arithmetic. Its results differ between machines and languages in the last bit, and in how a
  product and a sum are fused. Its bits, its total order and its JSON are exact, and those are built in.
- Lean's `Float` reads a float from a JSON number, to the nearest float, and nothing else uses `Float`. A float is
  written with whole numbers alone, as the shortest number that reads back to the same bits (`Flow/Float.lean`).
- An integer beyond 2^53 is JSON text, because a JSON reader in most languages gives a double.
- A date is a count of days, by the standard arithmetic of the proleptic Gregorian calendar. That it and its
  inverse agree is tested for every day from `0001-01-01` to `9999-12-31`, and not proved.
- A map is its entries in order, not a tree or a table, so that equal maps are equal values and JSON has one form.
  A key is a type whose values are whole numbers or text. A `Decimal` isn't, because `1.0` and `1.00` are one number
  and two values.
- `Json` is kept as compact text with its names in order. Each operation on it reads the text and takes one step.
- The fading echo's `fade` counts the pieces it has seen, to know the first. The count of lines can't say, because
  the first piece may be empty.
- For a node that isn't a function, the search tries every output of the node's type that meets its `ensures`.
- A field the loader doesn't know is refused, so a misspelt `ensures` can't silently drop a promise.
- An example on a node must keep the node's `ensures`. One that doesn't is a fault.
- A `flow` node takes no `ensures`. What it gives is what its flow ends with, and nothing would check the promise.
- `flow step` is the step that `run` takes, with nothing after it. After an `each` edge over an empty list, the
  gathering node is next.
- `flow run` refuses a file with faults, because the theorems say nothing about one.
- The generator is a library of its own, `Emit/`, beside `Flow/` and `Prove/`. A module directly in `Emit/` is
  neutral: it reads a binding, computes fixtures and describes an interface, and holds no text in a language. A
  language's generator is a folder under it, `Emit/Py/` for Python, and registers in `Emit/Vocabularies.lean` and
  `Emit/Languages.lean`. `tools/test_seam.py` fails when a neutral module imports a language's, or one language's
  imports another's. The theorems and the library that
  proofs are checked against don't import it.
- The generator carries each expression's type as the type checker passes it down, because Python needs a class for
  every record and case. It gives every bound name a Python name nothing else in the function has, so a `let` can be
  an assignment and a `fold` a loop.
- A flow keeps the names of its declared types. They don't change what a type is. The generator names a class by
  them, or else by the first place the type is used.
- SHA-256 is written in Lean, in `Emit/Sha256.lean`, for the digest and the manifest. It isn't an operation of the
  flow language, which has `hash.sha256` as a provided interface.
- A scalar that Python's library can't hold exactly is a small class of the package: Lean compares values by their
  structure, so `Decimal` `1.0` isn't `1.00`, a `NaN` equals itself and `-0.0` isn't `0.0`. Python's `decimal` and
  `float` say otherwise.
- What the caller supplies is one object for each flow, `Supplied`, with a function for each effect or relation node
  and the `Supplied` of each flow it runs. One object passes down, and two flows may each have a node of one name.
- `run` checks every supplied answer against the node's `ensures` and raises `ContractBroken` when it fails. The
  proofs assume the contract, so a run past a broken one is covered by nothing.
- `run` is a loop: a node's `_at_<node>` returns a rest or the next node with its input. A bound of 5,000 would
  otherwise pass Python's limit of 1,000 frames.
- A call of a provided interface is a statement of its own in the Python, where Lean makes the call. `and` and `or`
  evaluate every part in Lean and stop early in Python, so a call written inside one would be skipped, and the two
  would rest at different calls.
- A fixture makes up what a provided interface answers, taking the values at the edges of its result's type in
  turn. With the first value alone a guard that calls an interface would never go the other way.
- The graph's digest is Lean's, for a `FlowCheck` too. The service once hashed the exported JSON itself, and the two
  digests of one graph differed. Now `flow digest` gives the one a check stores and an emit records.
- An emit record is a kind of its own, `FlowEmit`, one for each flow and package. It holds digests and never files, so
  Chthonios can say what a graph generates and whether a folder is current without holding the software.
- The `emit` verb needs the package's name. The program would name it after the file it is given, and the service's
  file has no name worth keeping.
- A binding gives directions and never source. A determined direction is a row in the generator, so only Lean decides
  what it generates. An instructed one is prose for an author, and decides no byte.
- The generator holds the words of one direction, the core's `supplied`, for an interface that a profile doesn't
  list and Python's library can't answer. Whatever writes the exported binding may not choose a default, so the
  program must, and `tools/test_directions.py` holds the words to the vocabulary's.
- The binding's digest is of what the binding says, not of its file. An emit then reads as out of date only when a
  byte of the package would change.
- One name for several flows tells them apart by the class of the input. In Python the caller builds an object of one
  class, so each flow's input must be a record of its own.
- `supplied` on an interface that Python's library could answer removes the default. The package then raises until
  someone supplies an answer.
- The fixture for `zone.to_instant` says that 01:30 on 7 November 2021 comes twice in New York, and that 02:30 on 14
  March 2021 never comes. Lean has no time zone data, so these two facts are written down and not computed. The
  generated test finds the other instant by going forward from an instant to a local time, which the default
  doesn't do.
- A fixture's digest for `hash.sha256` is the real one, from `Emit/Sha256.lean`: no value at the edges of `Bytes` is
  32 bytes long, so nothing else keeps the contract.
- The package's runtime lifts Python's limit on the digits of a whole number when it is imported. The setting is
  the process's, so it reaches the caller's own code. The other way, converting in pieces at every place a number
  is read or written, is some thirty places to keep right.

## License

[MIT](LICENSE)
