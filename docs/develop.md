# Work on it

How to build and test this repository, and the decisions behind it.

- [Build and run](#build-and-run)
- [Decisions](#decisions)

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
