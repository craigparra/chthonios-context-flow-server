import Emit.Binding
import Emit.File
import Emit.Graph
import Emit.Rs.Vocabulary
/-! The package `flow emit` writes for a flow in Rust. -/
namespace Emit.Rs
open Flow
open Lean (Json)

/-- Whether a path of a package is of a file made once: a body, which is the reader's to write. -/
def isBody (_path : String) : Bool := false

def package (_file : Json) (_flows : List Flow) (_flowName : String) (_b : Binding) (_verdict : String) : Except String (List File) :=
  throw "the binding: flow emit writes no Rust package yet"

end Emit.Rs
