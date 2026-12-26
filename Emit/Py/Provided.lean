import Emit.Py.Run
import Emit.Binding
/-!
`provided.py`: the provided interfaces a package's flows call.

`Provided` is what a caller gives to `run`: a method for each interface. `Standard` is what `run` uses without one:
the binding's default for each interface that has one, and no answer for the rest. A contract becomes a check, which
the tests hold each default to.
-/
namespace Emit.Py
open Flow

/-- What the package answers an interface with, or none where the direction leaves it to whoever uses the package.
Each determined `provides` row has its Python here. -/
def defaultOf (b : Binding) (interface : String) : Option Default :=
  let t := b.answers interface
  if t.mode != "determined" then none
  else if t.term == "flow-bind-py:later-instant" then some (zoneInstantDefault true)
  else standardDefault interface

/-- The provided interfaces the flows' emitted code calls, each once: the standard ones in their own order, then the
flows' own. Two that would share a method are refused by name. -/
def calledProvided (flows : List Flow) : Except String (List Provided) := do
  let mut found : List Provided := []
  for f in flows do
    for name in flowCalls f do
      match f.provided.find? (·.name == name) with
      | none => throw s!"flow {f.name}: no provided interface is called {name}"
      | some d =>
        if found.contains d then continue
        match found.find? (fun x => providedFn x.name == providedFn d.name) with
        | some x =>
          if x.name == d.name then
            throw s!"the provided interface {d.name} has two signatures in the flows of one package, and Provided has one method for it"
          else throw s!"the provided interfaces {x.name} and {d.name} would both be the Python method {providedFn d.name}"
        | none => found := found ++ [d]
  let standard := standardProvided.filter found.contains
  pure (standard ++ found.filter (fun d => !standard.contains d))

/-- The Python names of an interface's parameters, and of its result in a contract. -/
def providedParams (d : Provided) : List String × String :=
  let names := distinct (d.params.names.map safe) ["self"]
  (names, (distinct ["out"] names).headD "out")

def providedHint (d : Provided) : String := camel (providedFn d.name)

/-- The Python types of an interface's parameters, and of its result. -/
def providedTypes (d : Provided) : M (List String × String) := located s!"the provided interface {d.name}" (do
  let ps ← d.params.toList.mapM (fun (p, t) => tyName (providedHint d ++ camel p) t)
  pure (ps, ← tyName (providedHint d ++ "Result") d.res))

/-- Names the types of every interface, so that the modules and the codec agree on them. -/
def nameProvided (ds : List Provided) : M Unit := do
  for d in ds do
    let _ ← providedTypes d

/-- What holds a default: the tests of `tests/test_provided.py`. -/
def heldBy (d : Provided) : String :=
  "tests/test_provided.py: its type" ++ (if d.ensures.isSome then ", its contract" else "")
    ++ (if d.name == "hash.sha256" then ", and digests Lean computes" else "")
    ++ (if d.name == "zone.to_instant" then ", and which instant a local time that comes twice gives" else "")

/-- The manifest's list: each interface the package calls, the direction that answers it, its default, and what
holds the default. -/
def providedManifest (b : Binding) (ds : List Provided) : Lean.Json :=
  .arr (ds.map (fun d =>
    let direction := ("direction", Lean.Json.str (b.answers d.name).term)
    match defaultOf b d.name with
    | some dflt => Lean.Json.mkObj [("interface", .str d.name), direction, ("default", .str dflt.uses), ("held", .str (heldBy d))]
    | none => Lean.Json.mkObj [("interface", .str d.name), direction, ("default", .null), ("held", .null)])).toArray

def contractFn (d : Provided) : String := s!"_keeps_{providedFn d.name}"

/-- The text of `provided.py`, without its header, and the names of `_runtime.py` it uses. -/
def providedModule (b : Binding) (ds : List Provided) : M (String × List String) := do
  let mut stubs : List String := []
  let mut methods : List (List String) := []
  let mut contracts : List (List String) := []
  let mut table : List String := []
  let mut imports : List String := []
  let mut needs : List String := ["NoAnswer"]
  for d in ds do
    let (names, out) := providedParams d
    let (types, resT) ← providedTypes d
    let params := ", ".intercalate ((names.zip types).map (fun (n, t) => s!"{n}: {t}"))
    let sig := s!"def {providedFn d.name}(self{if params.isEmpty then "" else ", " ++ params}) -> {resT}:"
    stubs := stubs ++ [sig ++ " ..."]
    match defaultOf b d.name with
    | some dflt =>
      let cls ← match d.res.optOf? with
        | some inner => tyName (providedHint d ++ "Result") inner
        | none => pure resT
      imports := imports ++ dflt.imports
      needs := needs ++ dflt.needs
      methods := methods ++ [[sig, s!"    \"\"\"{d.name}, by Python's {dflt.uses}: the binding's choice.\"\"\""]
        ++ indent (dflt.source.map (·.replace "RESULT" cls))]
    | none =>
      let told := b.answers d.name
      methods := methods ++ [[sig, s!"    \"\"\"{d.name} has no default: there is no answer until the caller supplies one.", "",
        s!"    {told.term}: {docProse told.comment}\"\"\"",
        s!"    raise NoAnswer({", ".intercalate ([pyString d.name] ++ names)})"]]
    match d.ensures with
    | none => pure ()
    | some ens =>
      let nm ← get
      let bound := (d.params.names.zip names) ++ [("out", out)]
      let scope : Scope := {
        names := bound.reverse, hint := providedHint d ++ "Record",
        used := pyKeywords ++ pyBuiltins ++ runtimeNames ++ nm.used ++ bound.map (·.2) }
      let (c, sc) ← located s!"the contract of the provided interface {d.name}"
        ((compile (("out", d.res) :: d.params.toList.reverse) .bool ens).run scope)
      needs := needs ++ sc.needs
      contracts := contracts ++ [[s!"def {contractFn d}({if params.isEmpty then "" else params ++ ", "}{out}: {resT}) -> bool:",
        s!"    \"\"\"Whether a result keeps the contract of {d.name}: {docText d.ensuresText}\"\"\""]
        ++ indent (c.stmts ++ [s!"return {c.expr}"])]
      table := table ++ [s!"{pyString d.name}: {contractFn d},"]
  let between := fun (blocks : List (List String)) => "\n\n".intercalate (blocks.map (fun b => "\n".intercalate (indent b)))
  let body := "\n\n\n".intercalate ([
      "class Provided(Protocol):\n"
        ++ "    \"\"\"What answers the provided interfaces the flows call. Each is a function of its arguments alone: the same\n"
        ++ "    arguments always give the same answer. One raises NoAnswer where it has none, and the run rests there.\"\"\"\n\n"
        ++ between (stubs.map (fun s => [s])),
      "class Standard:\n"
        ++ "    \"\"\"What `run` uses when it is given no other: the binding's choice for each interface Python's library can\n"
        ++ "    answer, and no answer for the rest. Nothing is proved of a default. The tests hold each to its interface's\n"
        ++ "    type and contract.\"\"\"\n\n"
        ++ between methods]
    ++ contracts.map (fun b => "\n".intercalate b)
    ++ ["# The check of each interface that states a contract, by the interface's name.\n_CONTRACTS: dict[str, Callable[..., bool]] = {"
        ++ String.join ((indent table).map (fun l => "\n" ++ l)) ++ (if table.isEmpty then "}" else "\n}")])
  let words := wordsIn body
  let nm ← get
  let typeNames := sortedNames (nm.typeNames.filter words.contains)
  let runtime := sortedNames ((needs.filter (fun n => !nm.typeNames.contains n)).filter words.contains)
  let head := ["from __future__ import annotations", ""]
    ++ sortedNames ((imports ++ ["from typing import Callable, Protocol"]).filter (·.startsWith "import "))
    ++ sortedNames ((imports ++ ["from typing import Callable, Protocol"]).filter (·.startsWith "from "))
    ++ ["", s!"from ._runtime import {", ".intercalate runtime}"]
    ++ (if typeNames.isEmpty then [] else [s!"from .types import {", ".intercalate typeNames}"])
  pure ("\n".intercalate head ++ "\n\n\n" ++ body ++ "\n", runtime)

end Emit.Py
