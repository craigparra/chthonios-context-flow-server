# The flow language

What a flow may be written with: its types, its operations and the interfaces it may call. A node's `transform` and `ensures`, and
an edge's `guard`, `bind` and `each`, are written in it. Only the Lean program reads it.

- [Types](#types)
- [Operations](#operations)
- [Provided interfaces](#provided-interfaces)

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

[examples/order.json](../examples/order.json) uses them. Its flow, `order-total`, takes an order with a `Uuid`, the
`Instant` it was placed, lines of a `Decimal` price and a `UInt16` quantity, and terms in days as a `UInt8`. It gives
the total at two places, rounded half to even, the `Date` it is due, and a `Map` of the units of each SKU. An order
with no lines is handed off.

```bash
docker run --rm chthonios/context-flow-server:unstable check /examples/order.json --proofs /examples/order.proofs.json
docker run --rm chthonios/context-flow-server:unstable run /examples/order.json order-total /examples/order-in.json
```

The first prints `flow order-total: sound`. The flow promises that the due date isn't before the day the order was
placed and that there are no more SKUs than lines, and [examples/order.proofs.json](../examples/order.proofs.json) proves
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

An operation is a row in [Flow/Ops.lean](../Flow/Ops.lean). The text operations are defined in
[Flow/Text.lean](../Flow/Text.lean) on lists of code points.

## Provided interfaces

A **provided interface** is a function a flow uses and doesn't define: a pattern match, a hash, a conversion between
time zones. A flow calls one inside an expression, as `group.name(arguments)`:

```text
Labelled { key: to_hex(hash.sha256(in.data)), image: regex.matches("[.](../png|jpg)$", in.name) }
```

It is **pure**: the same arguments always give the same answer. Something with an effect, such as a clock, a random
identifier or a network call, is a node of kind `effect` or `relation`, as before.

Lean doesn't know what a provided interface answers. It knows its signature and, where one is stated, its contract.
So `flow check` types every call, and [a proof](commands.md#prove-an-obligation) may use a contract and nothing else about the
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
[Flow/Provided.lean](../Flow/Provided.lean).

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

The third example, [examples/label.json](../examples/label.json), is one flow, `label-file`. It takes a file's name
and bytes, and labels it: `key` is the SHA-256 of the bytes in hex, and `image` says whether the name ends in `.png`
or `.jpg`. It promises that the key has 64 characters. That holds only because `hash.sha256` promises 32 bytes, so
the proof, in [examples/label.proofs.json](../examples/label.proofs.json), uses the contract:

```bash
docker run --rm chthonios/context-flow-server:unstable check /examples/label.json --proofs /examples/label.proofs.json
```

```text
flow label-file: sound
  proved   ensures label: for every in, with out the transform's output: match out { Labelled l => size(l.key) == 64 }
           by the proof key-is-64-characters
  assumed  hash.sha256: size(out) == 32
```

A run needs what the two interfaces answer. Without them it names the first call it needs, and with
[examples/label-answers.json](../examples/label-answers.json) it ends:

```bash
docker run --rm chthonios/context-flow-server:unstable run /examples/label.json label-file /examples/label-in.json
docker run --rm chthonios/context-flow-server:unstable run /examples/label.json label-file /examples/label-in.json \
  --answers /examples/label-answers.json
```

The first rests at `{"unanswered": "hash.sha256", "node": "label", "in": {"data": "YWJj"}}`. The second ends at
`Labelled`, with the key `ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad` and `image` true.
