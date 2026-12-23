import Lean.Data.Json
import Emit.Sha256
/-! The generator's version and the digest of a graph. -/
namespace Emit
open Lean (Json)

/-- The generator's version. It changes whenever the bytes written for some flow would change. -/
def version : String := "0.2.0"

/-- The digest of a flow file: the SHA-256 of its JSON, compact, with every object's keys in order. -/
def digestOf (file : Json) : String := sha256Text file.compress

end Emit
