import Emit.Py.Text
import Emit.Examples
/-!
Python's check of a body against its examples, and the script that breaks a body to try them. Both are texts under
`Emit/Py/runtime`, with the package's name and the judged bodies written in. They are read when this module is built.
-/
namespace Emit.Py
open Flow

def examplesText : String := include_str "runtime/examples.py"
def mutationText : String := include_str "runtime/mutation.py"

/-- `tests/examples.py`. `bodies` is each judged node's flow, name, body module and function, then its
flow's module, the function that holds an output to its ensures, and whether that asks a provided interface. -/
def examplesScript (package : String) (bodies : List (String × String × String × String × String × String × Bool)) : String :=
  (examplesText.replace "__PACKAGE__" package).replace "__BODIES__"
    ("\n".intercalate (bodies.map (fun (flow, node, module, function, flowModule, ensures, asks) =>
      s!"    ({pyString flow}, {pyString node}): ({pyString module}, {pyString function}, {pyString flowModule}, {pyString ensures}, {if asks then "True" else "False"}),")))

/-- `tests/mutation.py`, which breaks only the files of `bodies`, each after its node as `<flow>/<node>`. -/
def mutationScript (bodies : List (String × String)) : String :=
  mutationText.replace "__BODIES__" ("\n".intercalate (bodies.map (fun (key, p) => s!"    ({pyString key}, {pyString p}),")))

end Emit.Py
