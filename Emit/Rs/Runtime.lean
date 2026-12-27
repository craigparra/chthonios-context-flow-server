/-!
The Rust every package holds, whatever its flows: JSON, the values Rust has no type for, the operations, how a run
rests, and what every test file uses. Each is a file under `runtime/`, so that it is read and compiled as Rust. Lake
doesn't see a change to one: `Tests/RsEmit.lean` holds this module to the files, and says to build it again.
-/
namespace Emit.Rs

def jsonSource : String := include_str "runtime/json.rs"
def rtSource : String := include_str "runtime/rt.rs"
def opsSource : String := include_str "runtime/ops.rs"
/-- The part of `rest.rs` that is the same in every package. `HELD_ARMS` stands for the arms of `Held::to_json`. -/
def restSource : String := include_str "runtime/rest.rs"
/-- The part of `tests/common/mod.rs` that is the same in every package. -/
def commonSource : String := include_str "runtime/common.rs"

/-- The part of `cli.rs` that is the same in every package: how a command's arguments become its flow's input, and
how a rest becomes what the command writes and its exit code. -/
def cliSource : String := include_str "runtime/cli.rs"
/-- The part of `tests/cli.rs` that is the same in every package. -/
def cliTestSource : String := include_str "runtime/cli_test.rs"
/-- What every package's `api.rs` holds, whatever its routes. -/
def apiSource : String := include_str "runtime/api.rs"
/-- What every package's `tests/api.rs` holds, whatever its routes. -/
def apiTestSource : String := include_str "runtime/api_test.rs"

/-- `tests/judge/examples.rs`: each judged body, run on its examples. `__LIB__` stands for the library's name, and
`__COUNT__` and `__BODIES__` for the judged bodies. -/
def examplesSource : String := include_str "runtime/examples.rs"
/-- `tests/judge/mutation.rs`: each judged body broken, and its examples run on each break. `__BODIES__` stands for
the judged bodies' files. -/
def mutationSource : String := include_str "runtime/mutation.rs"

/-- Each file of the runtime, by its name under `Emit/Rs/runtime/`. -/
def runtimeSources : List (String × String) :=
  [("json.rs", jsonSource), ("rt.rs", rtSource), ("ops.rs", opsSource), ("rest.rs", restSource), ("common.rs", commonSource),
   ("cli.rs", cliSource), ("cli_test.rs", cliTestSource), ("api.rs", apiSource), ("api_test.rs", apiTestSource),
   ("examples.rs", examplesSource), ("mutation.rs", mutationSource)]

end Emit.Rs
