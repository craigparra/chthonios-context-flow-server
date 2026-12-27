/-!
`runtime.js` and the tests' `harness.js`: the two fixed texts every package holds whole. And the fixed text of each
layer over the library, which only a package with that layer holds.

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

/-- What `src/cli.js` holds whatever its commands are: what reads the arguments, runs the flow and writes the result. -/
def cliHelpers : String := include_str "runtime/cli.js"

/-- What `test/cli.test.js` holds whatever its commands are. -/
def cliTestHelpers : String := include_str "runtime/cli.test.js"

/-- What an API's module holds whatever its operations and its framework are: what reads a request and writes a reply. -/
def apiHelpers : String := include_str "runtime/api.js"

/-- How Express hands a request over and takes a reply back. -/
def apiExpressHelpers : String := include_str "runtime/api-express.js"

/-- How Hono does. -/
def apiHonoHelpers : String := include_str "runtime/api-hono.js"

/-- What `test/api.test.js` holds whatever its API and its framework are. -/
def apiTestHelpers : String := include_str "runtime/api.test.js"

/-- How the tests call an Express application, and what they hold it to alone. -/
def apiExpressTestHelpers : String := include_str "runtime/api-express.test.js"

/-- How the tests call a Hono application, and what they hold it to alone. -/
def apiHonoTestHelpers : String := include_str "runtime/api-hono.test.js"

/-- `scripts/examples.js`, without its header and its bodies: what runs each judged body on its examples. -/
def examplesText : String := include_str "runtime/examples.js"

/-- `scripts/mutation.js`, without its header and its bodies: what breaks a judged body to try its examples. -/
def mutationText : String := include_str "runtime/mutation.js"

end Emit.Js
