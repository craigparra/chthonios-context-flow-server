import Emit.Run
/-!
`codec.py`: each type from JSON and to JSON, as `Value.fromJson` reads it and `Value.toJson` prints it, and a rest
as `flow run` prints it. The fixtures are that JSON, so the tests reach the code through these functions.
-/
namespace Emit
open Flow

/-- What `codec.py` always holds. -/
def codecHelpers : List String := [
  "def _wrong(path: str, expected: str, found: Any) -> ValueError:",
  "    return ValueError(f\"{path}: expected {expected}, got {json.dumps(found)[:60]}\")",
  "",
  "",
  "def _same(v: Any) -> Any:",
  "    return v",
  "",
  "",
  "def _bool(j: Any, path: str = \"$\") -> bool:",
  "    if not isinstance(j, bool):",
  "        raise _wrong(path, \"a Bool\", j)",
  "    return j",
  "",
  "",
  "def _int(j: Any, path: str = \"$\") -> int:",
  "    \"\"\"A whole number: a JSON number with no fraction, or, beyond 2**53 either way, its digits as text.\"\"\"",
  "    if isinstance(j, bool):",
  "        raise _wrong(path, \"an Int\", j)",
  "    if isinstance(j, int):",
  "        return j",
  "    if isinstance(j, float) and j.is_integer():",
  "        return int(j)",
  "    if isinstance(j, str) and re.fullmatch(r\"-?(0|[1-9][0-9]*)\", j) and j != \"-0\" and abs(int(j)) > _EXACT:",
  "        return int(j)",
  "    raise _wrong(path, \"an Int\", j)",
  "",
  "",
  "def _int_json(v: int) -> Any:",
  "    return v if abs(v) <= _EXACT else str(v)",
  "",
  "",
  "def _text(j: Any, path: str = \"$\") -> str:",
  "    if not isinstance(j, str):",
  "        raise _wrong(path, \"Text\", j)",
  "    return j",
  "",
  "",
  "def _list_of(item: Callable[[Any, str], Any]) -> Callable[[Any, str], list]:",
  "    def read(j: Any, path: str = \"$\") -> list:",
  "        if not isinstance(j, list):",
  "            raise _wrong(path, \"a list\", j)",
  "        return [item(x, f\"{path}[{i}]\") for i, x in enumerate(j)]",
  "",
  "    return read",
  "",
  "",
  "def _list_json(item: Callable[[Any], Any]) -> Callable[[list], Any]:",
  "    return lambda vs: [item(v) for v in vs]",
  "",
  "",
  "def _optional(inner: Callable[[Any, str], Any]) -> Callable[[Any, str], Any]:",
  "    return lambda j, path=\"$\": None if j is None else inner(j, path)",
  "",
  "",
  "def _optional_json(inner: Callable[[Any], Any]) -> Callable[[Any], Any]:",
  "    return lambda v: None if v is None else inner(v)",
  "",
  "",
  "def _object(j: Any, path: str) -> dict:",
  "    if not isinstance(j, dict):",
  "        raise _wrong(path, \"an object\", j)",
  "    return j",
  "",
  "",
  "def _field(o: dict, name: str, path: str, read: Callable[[Any, str], Any]) -> Any:",
  "    if name not in o:",
  "        raise ValueError(f\"{path}: the field {name} is missing\")",
  "    return read(o[name], f\"{path}.{name}\")",
  "",
  "",
  "def _optional_field(o: dict, name: str, path: str, read: Callable[[Any, str], Any]) -> Any:",
  "    \"\"\"An optional field may be left out.\"\"\"",
  "    return None if o.get(name) is None else read(o[name], f\"{path}.{name}\")",
  "",
  "",
  "def _tagged(j: Any, path: str, cases: tuple[str, ...]) -> dict:",
  "    if not isinstance(j, dict) or not isinstance(j.get(\"tag\"), str):",
  "        raise _wrong(path, f\"an object with a tag, one of {list(cases)}\", j)",
  "    if j[\"tag\"] not in cases:",
  "        raise ValueError(f\"{path}: unknown case {j['tag']}: expected one of {list(cases)}\")",
  "    return j"]

/-- The codec functions' names, by class or alias: `fade_input` for `FadeInput`. Two that would share one are
numbered. -/
def codecStems (nm : Named) : List (String × String) :=
  let names := nm.records.map (·.2) ++ nm.cases.map (·.2) ++ nm.unions.map (·.2)
  names.foldl (fun acc name =>
    let base := snake name
    let stem := (([base] ++ (List.range 1000).map (fun i => s!"{base}_{i + 2}")).find?
      (fun c => !acc.any (·.2 == c))).getD base
    acc ++ [(name, stem)]) []

/-- The name of the Python type that `t` is, when it has a class or an alias. -/
def typeNameOf (nm : Named) (t : Ty) : Option String :=
  match t with
  | .record fs => nm.records.lookup fs
  | .union cs =>
    match nm.unions.lookup cs with
    | some a => some a
    | none =>
      match cs with
      | .cons c ct .nil => nm.cases.lookup (c, ct)
      | _ => none
  | _ => none

/-- A Python expression for the function that reads `t` from JSON, or writes it when `write`. -/
partial def codecFor (nm : Named) (write : Bool) (t : Ty) : Except String String :=
  let stems := codecStems nm
  let named := fun (name : String) => s!"{(stems.lookup name).getD (snake name)}_{if write then "to" else "from"}_json"
  match t with
  | .bool => pure (if write then "_same" else "_bool")
  | .int => pure (if write then "_int_json" else "_int")
  | .text => pure (if write then "_same" else "_text")
  | .list et => do
    let inner ← codecFor nm write et
    pure (if write then (if inner == "_same" then "_same" else s!"_list_json({inner})") else s!"_list_of({inner})")
  | _ =>
    match t.optOf? with
    | some inner => do
      let c ← codecFor nm write inner
      pure (if write then (if c == "_same" then "_same" else s!"_optional_json({c})") else s!"_optional({c})")
    | none =>
      match typeNameOf nm t with
      | some name => pure (named name)
      | none => throw s!"flow emit can't yet emit the type {t.show}"

/-- The text of `codec.py`, without its header. -/
def codecModule (nm : Named) (flows : List Flow) : Except String String := do
  let stems := codecStems nm
  let stem := fun (name : String) => (stems.lookup name).getD (snake name)
  let mut blocks : List (List String) := []
  for (fs, name) in nm.records do
    let reads ← fs.toList.mapM (fun (f, ft) => do
      match ft.optOf? with
      | some inner => pure s!"{pyField fs f}=_optional_field(o, {pyString f}, path, {← codecFor nm false inner}),"
      | none => pure s!"{pyField fs f}=_field(o, {pyString f}, path, {← codecFor nm false ft}),")
    let writes ← fs.toList.mapM (fun (f, ft) => do
      let c ← codecFor nm true ft
      pure s!"{pyString f}: {if c == "_same" then s!"v.{pyField fs f}" else s!"{c}(v.{pyField fs f})"}")
    blocks := blocks ++ [
      [s!"def {stem name}_from_json(j: Any, path: str = \"$\") -> {name}:"] ++ indent (
        if reads.isEmpty then ["_object(j, path)", s!"return {name}()"]
        else ["o = _object(j, path)", s!"return {name}("] ++ indent reads ++ [")"]),
      [s!"def {stem name}_to_json(v: {name}) -> Any:", "    return {" ++ ", ".intercalate writes ++ "}"]]
  for ((c, ct), name) in nm.cases do
    if ct == Ty.unit then
      blocks := blocks ++ [
        [s!"def {stem name}_from_json(j: Any, path: str = \"$\") -> {name}:",
         s!"    _tagged(j, path, ({pyString c},))", s!"    return {name}()"],
        [s!"def {stem name}_to_json(v: {name}) -> Any:", "    return {\"tag\": " ++ pyString c ++ "}"]]
    else
      let w ← codecFor nm true ct
      blocks := blocks ++ [
        [s!"def {stem name}_from_json(j: Any, path: str = \"$\") -> {name}:",
         s!"    o = _tagged(j, path, ({pyString c},))",
         s!"    if \"value\" not in o:",
         s!"        raise ValueError(f\"{"{path}"}: the case {c} needs a value\")",
         s!"    return {name}({← codecFor nm false ct}(o[\"value\"], f\"{"{path}"}.value\"))"],
        [s!"def {stem name}_to_json(v: {name}) -> Any:",
         "    return {\"tag\": " ++ pyString c ++ ", \"value\": " ++ (if w == "_same" then "v.value" else s!"{w}(v.value)") ++ "}"]]
  for (cs, name) in nm.unions do
    let classes := cs.toList.map (fun (c, ct) => (c, (nm.cases.lookup (c, ct)).getD c))
    blocks := blocks ++ [
      [s!"def {stem name}_from_json(j: Any, path: str = \"$\") -> {name}:",
       s!"    o = _tagged(j, path, ({", ".intercalate (classes.map (fun (c, _) => pyString c))},))",
       "    match o[\"tag\"]:"]
        ++ indent (indent (classes.flatMap (fun (c, cls) =>
            [s!"case {pyString c}:", s!"    return {stem cls}_from_json(j, path)"])))
        ++ [s!"    raise _wrong(path, \"a case\", j)"],
      [s!"def {stem name}_to_json(v: {name}) -> Any:", "    match v:"]
        ++ indent (indent (classes.flatMap (fun (_, cls) => [s!"case {cls}():", s!"    return {stem cls}_to_json(v)"])))
        ++ [s!"    raise TypeError(f\"not a {name}: " ++ "{v!r}\")"]]
  -- The tables by role, for the tests and for a rest.
  let key := fun (f : Flow) (n : Node) => s!"({pyString f.name}, {pyString n.name})"
  let mut inFrom : List String := []
  let mut inTo : List String := []
  let mut outFrom : List String := []
  let mut outTo : List String := []
  let mut ended : List String := []
  for f in flows do
    for n in f.nodes do
      inFrom := inFrom ++ [s!"{key f n}: {← codecFor nm false n.inTy},"]
      inTo := inTo ++ [s!"{key f n}: {← codecFor nm true n.inTy},"]
      if !n.out.toList.isEmpty then
        outFrom := outFrom ++ [s!"{key f n}: {← codecFor nm false (.union n.outW)},"]
        outTo := outTo ++ [s!"{key f n}: {← codecFor nm true (.union n.outW)},"]
      for c in n.ends do
        match n.out.find? c with
        | some ct =>
          if ct != Ty.unit then
            ended := ended ++ [s!"({pyString f.name}, {pyString n.name}, {pyString c}): {← codecFor nm true ct},"]
        | none => pure ()
  let table := fun (name doc : String) (rows : List String) =>
    [s!"# {doc}", s!"{name}: dict[tuple, Callable] = " ++ "{"] ++ indent rows ++ ["}"]
  blocks := blocks ++ [
    table "INPUT_FROM_JSON" "A node's input from JSON, by flow and node." inFrom,
    table "INPUT_TO_JSON" "A node's input to JSON, by flow and node." inTo,
    table "OUTPUT_FROM_JSON" "A node's output from JSON, by flow and node." outFrom,
    table "OUTPUT_TO_JSON" "A node's output to JSON, by flow and node." outTo,
    table "_ENDED_TO_JSON" "What an ending carries, to JSON, by flow, node and case." ended,
    ["def rest_to_json(rest: Rest) -> Any:",
     "    \"\"\"How a run rested, as `flow run` prints it.\"\"\"",
     "    match rest:",
     "        case Ended(flow, node, case, value):",
     "            j = {\"ended\": node, \"case\": case}",
     "            write = _ENDED_TO_JSON.get((flow, node, case))",
     "            if write is not None:",
     "                j[\"value\"] = write(value)",
     "            return j",
     "        case HandedOff(flow, node, input):",
     "            return {\"handedOff\": node, \"input\": INPUT_TO_JSON[(flow, node)](input)}",
     "        case NoEdge(flow, node, output, matching):",
     "            return {\"noEdge\": node, \"matching\": list(matching), \"output\": OUTPUT_TO_JSON[(flow, node)](output)}",
     "        case Waiting(flow, node):",
     "            return {\"waiting\": node}",
     "        case Unanswered(flow, node, input):",
     "            return {\"unanswered\": node, \"input\": INPUT_TO_JSON[(flow, node)](input)}",
     "    raise TypeError(f\"not a rest: {rest!r}\")"]]
  let names := sortedNames (nm.records.map (·.2) ++ nm.cases.map (·.2) ++ nm.unions.map (·.2))
  let head := ["from __future__ import annotations", "", "import json", "import re", "from typing import Any, Callable", "",
    "from ._runtime import Ended, HandedOff, NoEdge, Rest, Unanswered, Waiting"]
    ++ (if names.isEmpty then [] else [s!"from .types import {", ".intercalate names}"])
    ++ ["", "_EXACT = 2**53", "", ""] ++ codecHelpers
  pure ("\n".intercalate head ++ "\n\n\n" ++ "\n\n\n".intercalate (blocks.map (fun b => "\n".intercalate b)) ++ "\n")

end Emit
