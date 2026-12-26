import Emit.Py.Provided
/-!
`codec.py`: each type from JSON and to JSON, as `Value.fromJson` reads it and `Value.toJson` prints it, and a rest
as `flow run` prints it. The fixtures are that JSON, so the tests reach the code through these functions.
-/
namespace Emit.Py
open Flow

/-- What `codec.py` always holds. -/
def codecHelpers : List String := [
  "def _wrong(path: str, expected: str, found: Any) -> ValueError:",
  "    try:",
  "        shown = dumps(found)",
  "    except (TypeError, ValueError):",
  "        shown = repr(found)",
  "    return ValueError(f\"{path}: expected {expected}, got {shown[:60]}\")",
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
  "    if isinstance(j, decimal.Decimal) and j.is_finite() and j == j.to_integral_value():",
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

/-- What `codec.py` holds for the scalar types, each when the package has one that needs it. -/
def codecScalarHelpers : List (String × String) := [
  ("_of", r#"
def _of(kind: Any) -> Callable[[Any, str], Any]:
    """Reads a scalar class from what its `from_json` takes."""

    def read(j: Any, path: str = "$") -> Any:
        try:
            return kind.from_json(j)
        except ValueError as error:
            raise ValueError(f"{path}: {error}") from None

    return read
"#),
  ("_map_of", r#"
def _map_of(key: Callable[[Any, str], Any], value: Callable[[Any, str], Any], named: bool) -> Callable[[Any, str], dict]:
    """Reads a map: an object when its keys are text, or else an array of keys and values. No key comes twice."""

    def read(j: Any, path: str = "$") -> dict:
        found: dict = {}
        if named:
            pairs = [(key(name, f"{path}.{name}"), value(of, f"{path}.{name}")) for name, of in _object(j, path).items()]
        elif isinstance(j, list):
            pairs = []
            for i, entry in enumerate(j):
                if not isinstance(entry, dict) or "key" not in entry or "value" not in entry:
                    raise _wrong(f"{path}[{i}]", "an object with a key and a value", entry)
                pairs.append((key(entry["key"], f"{path}[{i}].key"), value(entry["value"], f"{path}[{i}].value")))
        else:
            raise _wrong(path, "an array of keys and values", j)
        for k, v in pairs:
            if k in found:
                raise ValueError(f"{path}: the key {k} appears twice")
            found[k] = v
        return found

    return read
"#),
  ("_map_json", r#"
def _map_json(key: Callable[[Any], Any], value: Callable[[Any], Any], named: bool) -> Callable[[dict], Any]:
    """Writes a map in the order of its keys."""
    if named:
        return lambda m: {key(k): value(m[k]) for k in sorted(m)}
    return lambda m: [{"key": key(k), "value": value(m[k])} for k in sorted(m)]
"#),
  ("_set_of", r#"
def _set_of(item: Callable[[Any, str], Any]) -> Callable[[Any, str], frozenset]:
    """Reads a set from an array in any order. No element comes twice."""

    def read(j: Any, path: str = "$") -> frozenset:
        if not isinstance(j, list):
            raise _wrong(path, "an array", j)
        found = [item(x, f"{path}[{i}]") for i, x in enumerate(j)]
        if len(set(found)) != len(found):
            raise ValueError(f"{path}: an element appears twice")
        return frozenset(found)

    return read
"#),
  ("_set_json", r#"
def _set_json(item: Callable[[Any], Any]) -> Callable[[frozenset], Any]:
    """Writes a set in the order of its elements."""
    return lambda s: [item(v) for v in sorted(s)]
"#),
  ("_to_json", r#"
def _to_json(v: Any) -> Any:
    return v.to_json()
"#),
  ("_sized", r#"
def _sized(name: str, least: int, greatest: int) -> Callable[[Any, str], int]:
    def read(j: Any, path: str = "$") -> int:
        number = _int(j, path)
        if not least <= number <= greatest:
            raise ValueError(f"{path}: expected {name}, from {least} to {greatest}, got {number}, which is outside it")
        return number

    return read
"#),
  ("_uuid", r#"
def _uuid(j: Any, path: str = "$") -> str:
    """A UUID in either case, as the lower case the flow language holds."""
    if isinstance(j, str):
        lowered = "".join(chr(ord(c) + 32) if "A" <= c <= "Z" else c for c in j)
        if is_uuid(lowered):
            return lowered
    raise _wrong(path, 'a Uuid, as "123e4567-e89b-12d3-a456-426614174000"', j)
"#),
  ("_uri", r#"
def _uri(j: Any, path: str = "$") -> str:
    if isinstance(j, str) and is_uri(j):
        return j
    raise _wrong(path, "a Uri: a scheme, a colon, and no space or control character", j)
"#),
  ("_bytes", r#"
def _bytes(j: Any, path: str = "$") -> bytes:
    """Bytes from Base64 with its padding. Only the one text for each run of bytes is read."""
    if isinstance(j, str):
        try:
            found = base64.b64decode(j, validate=True)
        except ValueError:
            found = None
        if found is not None and base64.b64encode(found).decode("ascii") == j:
            return found
    raise _wrong(path, "Bytes, as Base64 with its padding", j)
"#),
  ("_bytes_json", r#"
def _bytes_json(v: bytes) -> str:
    return base64.b64encode(v).decode("ascii")
"#)]

/-- The function of `codec.py` that reads a scalar from JSON, or writes it when `write`. -/
def scalarCodec (s : Scalar) (write : Bool) : String :=
  match s.range?, s with
  | some (lo, hi), _ => if write then "_int_json" else s!"_sized({pyString s.name}, {lo}, {hi})"
  | none, .uuid => if write then "_same" else "_uuid"
  | none, .uri => if write then "_same" else "_uri"
  | none, .bytes => if write then "_bytes_json" else "_bytes"
  | none, _ => if write then "_to_json" else s!"_of({s.name})"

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
  | .scalar s => pure (scalarCodec s write)
  | .opaque => pure (if write then "_to_json" else "_of(Json)")
  | .map kt vt => do
    let named := if kt.textKey then "True" else "False"
    pure s!"{if write then "_map_json" else "_map_of"}({← codecFor nm write kt}, {← codecFor nm write vt}, {named})"
  | .set et => do pure s!"{if write then "_set_json" else "_set_of"}({← codecFor nm write et})"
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
      | none => throw s!"flow emit has no codec for the type {t.show}, which it never named: a fault in the generator"

/-- The text of `codec.py`, without its header. -/
def codecModule (nm : Named) (flows : List Flow) (ds : List Provided := []) : Except String String := do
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
    table "_ENDED_TO_JSON" "What an ending carries, to JSON, by flow, node and case." ended]
    ++ (if nm.scalars.isEmpty then [] else [
      ["# Each scalar type the package holds, from JSON, by its name in the flow language.", "SCALAR_FROM_JSON: dict[str, Callable] = {"]
        ++ indent (nm.scalars.map (fun s => s!"{pyString s.name}: {scalarCodec s false},")) ++ ["}"],
      ["# Each scalar type the package holds, to JSON.", "SCALAR_TO_JSON: dict[str, Callable] = {"]
        ++ indent (nm.scalars.map (fun s => s!"{pyString s.name}: {scalarCodec s true},")) ++ ["}"]]) ++ [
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
     "            return {\"unanswered\": node, \"input\": INPUT_TO_JSON[(flow, node)](input)}"]
     ++ (if ds.isEmpty then [] else [
     "        case UnansweredCall(flow, node, interface, arguments):",
     "            write = PROVIDED_IN_TO_JSON[interface]",
     "            written = {name: to(value) for (name, to), value in zip(write.items(), arguments)}",
     "            return {\"unanswered\": interface, \"node\": node, \"in\": written}"])
     ++ ["    raise TypeError(f\"not a rest: {rest!r}\")"]]
  let mut pin : List String := []
  let mut pout : List String := []
  let mut pinFrom : List String := []
  let mut poutFrom : List String := []
  for d in ds do
    let each := fun (write : Bool) => do
      let cs ← d.params.toList.mapM (fun (p, t) => do pure s!"{pyString p}: {← codecFor nm write t}")
      pure (s!"{pyString d.name}: " ++ "{" ++ ", ".intercalate cs ++ "},")
    pin := pin ++ [← each true]
    pinFrom := pinFrom ++ [← each false]
    pout := pout ++ [s!"{pyString d.name}: {← codecFor nm true d.res},"]
    poutFrom := poutFrom ++ [s!"{pyString d.name}: {← codecFor nm false d.res},"]
  let ptable := fun (name doc kind : String) (rows : List String) =>
    [s!"# {doc}", s!"{name}: dict[str, {kind}] = " ++ "{"] ++ indent rows ++ ["}"]
  let provided := if ds.isEmpty then [] else [
    ptable "PROVIDED_IN_FROM_JSON" "A provided interface's arguments from JSON, by its name: each parameter, in order." "dict[str, Callable]" pinFrom,
    ptable "PROVIDED_IN_TO_JSON" "A provided interface's arguments to JSON, by its name: each parameter, in order." "dict[str, Callable]" pin,
    ptable "PROVIDED_OUT_FROM_JSON" "A provided interface's result from JSON, by its name." "Callable" poutFrom,
    ptable "PROVIDED_OUT_TO_JSON" "A provided interface's result to JSON, by its name." "Callable" pout]
  blocks := blocks.dropLast ++ provided ++ blocks.getLast?.toList
  let body := "\n\n\n".intercalate (blocks.map (fun b => "\n".intercalate b))
  let scalarHelpers := codecScalarHelpers.filter (fun (name, _) => (wordsIn body).contains name)
  let helpers := "\n".intercalate codecHelpers ++ String.join (scalarHelpers.map (fun (_, src) => "\n\n\n" ++ trimmed src))
  let words := wordsIn (helpers ++ body)
  let names := sortedNames (nm.typeNames.filter words.contains)
  let runtime := sortedNames (["Ended", "HandedOff", "NoEdge", "Rest", "Unanswered", "Waiting", "dumps", "loads"]
    ++ (if ds.isEmpty then [] else ["UnansweredCall"])
    ++ ["is_uri", "is_uuid"].filter words.contains)
  let head := ["from __future__ import annotations", ""]
    ++ (if words.contains "base64" then ["import base64"] else [])
    ++ ["import decimal", "import re", "from typing import Any, Callable", "",
    s!"from ._runtime import {", ".intercalate runtime}"]
    ++ (if names.isEmpty then [] else [s!"from .types import {", ".intercalate names}"])
    ++ ["", "__all__ = [\"INPUT_FROM_JSON\", \"INPUT_TO_JSON\", \"OUTPUT_FROM_JSON\", \"OUTPUT_TO_JSON\", "
          ++ (if ds.isEmpty then "" else "\"PROVIDED_IN_FROM_JSON\", \"PROVIDED_IN_TO_JSON\", \"PROVIDED_OUT_FROM_JSON\", \"PROVIDED_OUT_TO_JSON\", ")
          ++ "\"dumps\", \"loads\", \"rest_to_json\"]",
        "", "_EXACT = 2**53", "", ""]
  pure ("\n".intercalate head ++ helpers ++ "\n\n\n" ++ body ++ "\n")

end Emit.Py
