import Flow.Graph
import Flow.Typing
import Emit.Py.Text
import Emit.Py.Scalars
/-!
The names of a package's types.

The flow language's types are structures. Python's are named. This table gives each record, each case and each
union one name, by the name the flow declared for it, or else by the first place it is used. Two places with the
same structure share a class.
-/
namespace Emit.Py
open Flow

structure Named where
  /-- Every name taken at the top of a module. -/
  used : List String := ["Rest", "Ended", "HandedOff", "NoEdge", "Waiting", "Unanswered", "UnansweredCall", "Goto", "Supplied", "Provided",
    "ContractBroken", "NoAnswer", "Some", "Json", "run", "bodies", "Held"] ++ scalarNames
  /-- The scalar types the package holds, in the order they were met. -/
  scalars : List Scalar := []
  /-- The other types of `_runtime.py` the package holds: `Json`. -/
  extras : List String := []
  records : List (Fields × String) := []
  /-- A case and what it carries, to its class. -/
  cases : List ((String × Ty) × String) := []
  /-- A union of more than one case, to its alias. -/
  unions : List (Fields × String) := []
  /-- The text of each class, in the order they were named. -/
  classes : List (List String) := []
  aliases : List String := []

abbrev M := StateT Named (Except String)

def refuse (what : String) : M α :=
  throw s!"flow emit has no Python for {what}, which the checker never lets through: a fault in the generator"

/-- A name nothing else has: the one wanted, or that with a number after it. -/
def fresh (wanted : String) : M String := do
  let nm ← get
  let base := safe wanted
  let pick := (([base] ++ (List.range 1000).map (fun i => s!"{base}{i + 2}")).find? (fun c => !nm.used.contains c)).getD base
  set { nm with used := pick :: nm.used }
  pure pick

/-- The Python name of each field of a record. A keyword gets `_` after it, a name Python would mangle gets `f`
before it, and a name another field already has gets `_` until it is its own. -/
def pyFields (fs : Fields) : List (String × String) :=
  fs.names.foldl (fun acc f =>
    let base := if f.startsWith "__" then "f" ++ f else safe f
    let pick := ((List.range 100).map (fun i => base ++ String.ofList (List.replicate i '_'))).find?
      (fun c => !acc.any (·.2 == c))
    acc ++ [(f, pick.getD base)]) []

def pyField (fs : Fields) (f : String) : String := ((pyFields fs).lookup f).getD (safe f)

/-- Says where a refusal arose, unless it already says. -/
def located (place : String) (m : M α) : M α := fun s =>
  (m s).mapError (fun e => if (e.splitOn ": flow ").length > 1 then e else s!"{e}: {place}")

/-- Whether a value of the type can be Python's `None`, so that `T | None` would lose which it is. A `Json` can't:
JSON's null is `Json("null")`. -/
def noneable (t : Ty) : Bool := t.optOf?.isSome

mutual
/-- The Python type for `t`. A record, case or union not yet named is named after `hint`. -/
partial def tyName (hint : String) (t : Ty) : M String := do
  match t with
  | .bool => pure "bool"
  | .int => pure "int"
  | .text => pure "str"
  | .list et => do pure s!"list[{← tyName (hint ++ "Item") et}]"
  | .record fs =>
    match (← get).records.lookup fs with
    | some name => pure name
    | none => do
      let name ← fresh (camel hint)
      modify (fun nm => { nm with records := nm.records ++ [(fs, name)] })
      let lines ← fs.toList.mapM (fun (f, ft) => do pure s!"{pyField fs f}: {← tyName (name ++ camel f) ft}")
      let body := if lines.isEmpty then ["pass"] else lines
      modify (fun nm => { nm with classes := nm.classes ++ [["@dataclass(frozen=True)", s!"class {name}:"] ++ indent body] })
      pure name
  | .union cs =>
    match t.optOf? with
    | some inner =>
      if noneable inner then do
        -- No type a flow declares is one, but `first` of a list of optionals gives one.
        modify (fun nm => if nm.extras.contains "Some" then nm else { nm with extras := nm.extras ++ ["Some"] })
        pure s!"Some[{← tyName hint inner}] | None"
      else do pure s!"{← tyName hint inner} | None"
    | none =>
      match (← get).unions.lookup cs with
      | some name => pure name
      | none => do
        if cs.toList.isEmpty then refuse "a union with no cases"
        let names ← cs.toList.mapM (fun (c, ct) => caseClass c ct)
        match names with
        | [one] => pure one
        | _ => do
          let name ← fresh (camel hint)
          modify (fun nm => { nm with unions := nm.unions ++ [(cs, name)],
                                      aliases := nm.aliases ++ [s!"{name} = {" | ".intercalate names}"] })
          pure name
  | .scalar s => do
    modify (fun nm => if nm.scalars.contains s then nm else { nm with scalars := nm.scalars ++ [s] })
    pure (scalarName s)
  | .opaque => do
    modify (fun nm => if nm.extras.contains "Json" then nm else { nm with extras := nm.extras ++ ["Json"] })
    pure "Json"
  | .map k v => do pure s!"dict[{← tyName (hint ++ "Key") k}, {← tyName (hint ++ "Value") v}]"
  | .set et => do pure s!"frozenset[{← tyName (hint ++ "Item") et}]"
/-- The class of a case that carries `ct`. -/
partial def caseClass (c : String) (ct : Ty) : M String := do
  match (← get).cases.lookup (c, ct) with
  | some name => pure name
  | none => do
    let name ← fresh (camel c)
    modify (fun nm => { nm with cases := nm.cases ++ [((c, ct), name)] })
    let body ← if ct == Ty.unit then pure ["pass"] else do pure [s!"value: {← tyName (name ++ "Value") ct}"]
    modify (fun nm => { nm with classes := nm.classes ++ [["@dataclass(frozen=True)", s!"class {name}:"] ++ indent body] })
    pure name
end

/-- The class of a record type, named after `hint` when it is new. -/
def classOf (hint : String) (fs : Fields) : M String := tyName hint (.record fs)

/-- A node's Python name. -/
def nodeFn (n : Node) : String :=
  let s := snake n.name
  if moduleNames.contains s then s ++ "_" else s

def inputHint (n : Node) : String := camel n.name ++ "Input"
def outputHint (n : Node) : String := camel n.name ++ "Output"

/-- Names every type the flows declare, then every node's input and output, in the file's order. -/
def nameAll (flows : List Flow) : M Unit := do
  for f in flows do
    for (name, t) in f.types do
      let _ ← located s!"flow {f.name}, the type {name}" (tyName name t)
    for n in f.nodes do
      let _ ← located s!"flow {f.name}, node {n.name}" (tyName (inputHint n) n.inTy)
      if !n.out.toList.isEmpty then
        let _ ← located s!"flow {f.name}, node {n.name}" (tyName (outputHint n) (.union n.outW))
    match f.nodes.find? (fun n => f.nodes.any (fun m => m.name != n.name && nodeFn m == nodeFn n)) with
    | some n => throw s!"flow {f.name}: the node {n.name} and another would both be the Python function {nodeFn n}"
    | none => pure ()

def Named.build (flows : List Flow) : Except String Named := (·.2) <$> (nameAll flows).run {}

/-- The scalar types and `Json`, which are names of `_runtime.py`, in order of name. `bytes` is Python's own. -/
def Named.scalarNames (nm : Named) : List String :=
  ((((nm.scalars.filter (· != .bytes)).map scalarName) ++ nm.extras).toArray.qsort (· < ·)).toList

/-- Every name `types.py` gives: the classes, the aliases, and the scalar types it passes on from `_runtime.py`. -/
def Named.typeNames (nm : Named) : List String :=
  nm.records.map (·.2) ++ nm.cases.map (·.2) ++ nm.unions.map (·.2) ++ nm.scalarNames

/-- The text of `types.py`, without its header. -/
def Named.typesModule (nm : Named) : String :=
  let classes := nm.classes.map (fun c => "\n".intercalate c)
  let aliases := if nm.aliases.isEmpty then [] else ["\n".intercalate nm.aliases]
  let scalars := if nm.scalarNames.isEmpty then "" else s!"\n\nfrom ._runtime import {", ".intercalate nm.scalarNames}"
  let all := if nm.scalarNames.isEmpty then [] else
    [s!"__all__ = [{", ".intercalate (((nm.typeNames.toArray.qsort (· < ·)).toList).map pyString)}]"]
  "\n\n\n".intercalate (["from __future__ import annotations\n\nfrom dataclasses import dataclass" ++ scalars] ++ classes ++ aliases ++ all) ++ "\n"

end Emit.Py
