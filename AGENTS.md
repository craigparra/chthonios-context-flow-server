# chthonios-context-flow-server: agent guide

This repository holds the flow language and its checker, in Lean 4, and the service that checks stored flows. Start
with the [README](README.md), then the
[design](../chthonios-session-work/docs/superpowers/specs/2026-12-22-proved-flows-design.md). The board and the plans
are in `chthonios-session-work`.

## Rules

- **One meaning.** Only Lean evaluates the flow language. Never parse or evaluate it in another language, even in a
  test script.
- **No `sorry`, `admit` or new `axiom`** under `Flow/`. The theorems may depend only on `propext`, `Classical.choice`
  and `Quot.sound`. The build checks this.
- **Run everything in the container,** with `./dev.sh`. Lean may not be installed on the machine.
- **Write the test first** and watch it fail. Lean's tests are in `Tests/`, and `lake test` runs them. The
  service's are in `service/tests/`, and `pytest` runs them.
- **Names of flows, nodes and edges ignore case,** because Chthonios names do.
- **Lean reserves** `structure`, `open`, `case`, `from`, `in`, `end` and `at`. Don't use them as names.
- **Change a definition before a theorem's statement.** If a proof is hard, the definition is usually what is wrong.
  If a statement must change, record the new one in the README.
- **Add a dependency only when a proof needs it,** and say why in the README.
- **A scalar type is a row of `Scalar`:** its test, its JSON both ways, its samples. Add it to the README's table.
- **An operation is a row in `Flow/Ops.lean`:** its type, its meaning, and its part of `Op.sound`. It is total. Add it to
  the README's table. `Tests/Ops.lean` fails when one is missing there.
- **Ask Craig before pushing.**
- **A proof counts only through the kernel.** `Prove/Check.lean` builds the statement, replays the result through the
  kernel and lists the axioms. Never accept a proof on the elaborator's word, and never weaken a statement, a limit
  or `Prove/Lint.lean` to let a proof pass.
- **`Flow/` imports only `Lean.Data.Json` and `Lean.ToExpr`.** Whatever needs the elaborator goes in `Prove/`.
- **The service in `service/` holds no meaning.** It moves JSON between Chthonios and the Lean program. Only Chthonios
  calls it, and it calls only Chthonios. It keeps no state.
- **Nothing may make the service hear its own writes.** No Route passes a `FlowCheck` or a `FlowEmit`, and `events.py`
  ignores both.
- **The verbs are in two places:** `flow/verbs.yaml` and `flow-bind/verbs.yaml` in `chthonios-context`, and
  `service/flow_service/app.py`. Change them
  together. `deploy/e2e.sh` tests them on the demo stack.
- **A write of a `Binding`, a `Profile` or a `Direction` starts no work.** No Route passes one to the service, and
  `events.py` ignores them. The `check` verb of a `Binding` stores nothing.
- **The exporter, `service/flow_service/resources.py`, only reshapes.** It never parses, checks or evaluates
  the flow language. If it needs to know what a text field means, the work belongs in Lean. For a binding it resolves
  references and copies fields, and never asks whether a direction fits its slot, or whether an interface names a
  field, a case or a node the flow has.
- **The service keeps no files and no digest of its own.** A `FlowEmit` holds what the program printed: the graph's
  digest, the output's, the verdict. The service never hashes a flow or a package itself.
- **Only an API's modules import what has to be installed.** `api.py` and `api_models.py` import FastAPI and Pydantic.
  The library and `cli.py` import only the standard library, and nothing imports the API's modules.
- **A binding holds no source.** It names, and it refers to directions. A determined direction is a row in
  its language's vocabulary, `Emit/Py/Vocabulary.lean` for Python, with its Python in the generator, and gets one only with a checked-in package whose fixtures
  exercise it. An instructed direction decides no byte of the code.
- **A language's generator is its own folder,** `Emit/Py/` for Python, in its own namespace. A module directly in
  `Emit/` is neutral and imports no language's. A language registers in `Emit/Vocabularies.lean` and
  `Emit/Languages.lean`, and adds only its own lines there. `tools/test_seam.py` checks it.
- **A direction is in four places:** the Turtle and `shape.yaml` of `flow-bind` or a language's `flow-bind-<language>` in `chthonios-context`,
  the rows in its language's `Emit/<Language>/Vocabulary.lean`, and `examples/bindings/rows.json`, which `flow directions` prints. Change them
  together. `lake test` and `tools/test_directions.py` fail when they differ.
- **Another language's packages** are in `examples/emitted/<language>/`, with their bindings in
  `examples/bindings/<language>/`. `tools/emit_golden_<language>.sh` emits them and `tools/test_emitted_<language>.sh`
  runs their own tests. A language's runtime files under `Emit/<Language>/` are read into the program when it is
  built, and Lake doesn't see a change to one: a Lean test fails until the program is built again.
- **Examples judge a body, and are in one place for every language:** `examples/examples/`, which each language's
  binding of that flow holds as it is. A test never prints what a hidden one asks for. Python's scripts under
  `Emit/Py/runtime/` are read into the program when it is built, and `tools/emit_golden.sh` builds them again.
- **Each checked-in package has its binding in `examples/bindings/`.** `tools/emit_golden.sh` emits with it, and so does
  the image's build. Never edit a package by hand.
- **The emit record is in three places:** `checker.py` here, and the Turtle and `shape.yaml` of the `flow` vocabulary.
  Change them together.
- **The service never judges a proof.** It passes the stored `Proof`s to the program with the flow, at every check,
  and writes what the program found. It keeps no record that a proof once held.
- **The image's Lean library is what `flow library` lists.** The Dockerfile copies those modules and no others. Don't
  add the compiler or the rest of the toolchain to the image.
- **Three things say what a stored flow may hold:** the Lean loader here, and the Turtle and `shape.yaml` of the `flow`
  vocabulary in `chthonios-context`. Change them together. Where they differ, Lean is right.
- **`examples/corpus-check.json` and `corpus/flows.yaml` in `chthonios-context-praxes` are one flow.** Change them
  together. `tools/test_corpus_flows.py` fails when they differ.
