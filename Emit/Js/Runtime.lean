/-!
`runtime.js` and the tests' `harness.js`: the two fixed texts every package holds whole.

Each is written as JavaScript, in the files under `runtime/`, and is brought in here as it is. Nothing of a flow is in
either: a flow's own modules call the runtime with the flow's tables.
-/
namespace Emit.Js

def runtimeParts : List (String × String) := [
  ("core.js", include_str "runtime/core.js"),
  ("json.js", include_str "runtime/json.js"),
  ("scalars.js", include_str "runtime/scalars.js"),
  ("codec.js", include_str "runtime/codec.js"),
  ("ops.js", include_str "runtime/ops.js"),
  ("library.js", include_str "runtime/library.js"),
  ("engine.js", include_str "runtime/engine.js")]

/-- `src/runtime.js`, without its header. -/
def runtimeModule : String :=
  "// What every generated module of the package calls: how a run rests, JSON as Lean reads and writes it, the scalar\n"
  ++ "// types, the operations of the flow language, the provided interfaces it answers, and what follows a flow's graph. It imports nothing.\n\n"
  ++ String.join (runtimeParts.map (·.2))

/-- `test/harness.js`, without its header. -/
def harnessModule : String := include_str "runtime/harness.js"

/-- `test/runtime.test.js`, without its header: the runtime held where no fixture of Lean's reaches. -/
def runtimeTestModule : String := include_str "runtime/runtime.test.js"

end Emit.Js
