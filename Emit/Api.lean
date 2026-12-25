import Emit.OpenApi
/-!
A flow as an API: the FastAPI application, its models, and the cases its tests are given.

`api.py` and `api_models.py` are the only modules that know of content types and statuses, and the only ones that
import anything that has to be installed. A model holds the JSON form of what an operation reads, and is never
stricter than the codec: every input is read by the codec after the model has seen it, from the caller's own bytes,
so the library alone decides what a value is. A reply is written by the codec, as `flow run` prints it.
-/
namespace Emit

open Flow
open Lean (Json)

/-- Names a model's field can't take: Pydantic's own, which a field of that name would shadow. -/
def modelMembers : List String :=
  ["copy", "dict", "json", "schema", "validate", "construct", "parse_obj", "parse_raw", "parse_file", "from_orm", "schema_json",
   "update_forward_refs", "tag", "value",
   -- The types an annotation names. `str: str | None = None` would read its own default as the type.
   "str", "int", "float", "bool", "list"]

/-- Whether a field keeps its JSON name as its name in a model. -/
def plainField (f : String) : Bool :=
  !pyKeywords.contains f && !f.startsWith "_" && !f.startsWith "model_" && !modelMembers.contains f
    && f.toList.all (fun (c : Char) => c.isAlphanum || c == '_') && !(f.toList.headD '0').isDigit

/-- The type of a value's JSON form, for a model. It takes whatever the codec might: the codec decides. -/
partial def modelType (nm : Named) (t : Ty) : String :=
  match t with
  | .bool => "bool"
  | .int => "int | float | str"
  | .text => "str"
  | .opaque => "_t.Any"
  | .scalar s =>
    if s.range?.isSome then "int | float | str"
    else if s == .float32 || s == .float64 then "float | str"
    else "str"
  | .list et | .set et => s!"list[{modelType nm et}]"
  | .map kt vt => if kt.textKey then s!"dict[str, {modelType nm vt}]" else "list[_MapEntry]"
  | .record fs => (nm.records.lookup fs).getD "dict[str, _t.Any]"
  | .union cs =>
    match t.optOf? with
    | some inner => if noneable inner then "_t.Any" else s!"{modelType nm inner} | None"
    | none =>
      match nm.unions.lookup cs, cs with
      | some name, _ => name
      | none, .cons c ct .nil => (nm.cases.lookup (c, ct)).getD "_t.Any"
      | none, _ => "_t.Any"

/-- The models `t` needs, each once, each after the models it holds. -/
partial def modelsIn (nm : Named) (t : Ty) (seen : List (String × List String)) : List (String × List String) :=
  match t with
  | .list et | .set et => modelsIn nm et seen
  | .map kt vt => modelsIn nm vt (modelsIn nm kt seen)
  | .record fs =>
    match nm.records.lookup fs with
    | some name =>
      if seen.any (·.1 == name) then seen
      else
        let seen := fs.toList.foldl (fun acc (_, ft) => modelsIn nm ft acc) seen
        -- A field named as a model is in the same case: its annotation may name that model.
        let named := nm.records.map (·.2) ++ nm.cases.map (·.2) ++ nm.unions.map (·.2)
        let lines := (fs.toList.zip (List.range fs.toList.length)).map (fun ((f, ft), i) =>
          let optional := ft.optOf?.isSome
          if plainField f && !named.contains f then s!"{f}: {modelType nm ft}{if optional then " = None" else ""}"
          else s!"field_{i}: {modelType nm ft} = _p.Field({if optional then "default=None, " else ""}alias={pyString f})")
        seen ++ [(name, [s!"class {name}(_Model):"] ++ indent (if lines.isEmpty then ["pass"] else lines))]
    | none => fs.toList.foldl (fun acc (_, ft) => modelsIn nm ft acc) seen
  | .union cs =>
    match t.optOf? with
    | some inner => modelsIn nm inner seen
    | none =>
      let seen := cs.toList.foldl (fun acc (c, ct) =>
        let acc := modelsIn nm ct acc
        match nm.cases.lookup (c, ct) with
        | some name =>
          if acc.any (·.1 == name) then acc
          else acc ++ [(name, [s!"class {name}(_Model):", s!"    tag: _t.Literal[{pyString c}]"]
            ++ (if ct == Ty.unit then [] else [s!"    value: {modelType nm ct}"]))]
        | none => acc) seen
      match nm.unions.lookup cs with
      | some name =>
        if seen.any (·.1 == name) then seen
        else
          let cases := cs.toList.map (fun (c, ct) => (nm.cases.lookup (c, ct)).getD "_t.Any")
          seen ++ [(name, [s!"{name} = _t.Annotated[{" | ".intercalate cases}, _p.Field(discriminator=\"tag\")]"])]
      | none => seen
  | _ => seen

/-- `api_models.py`, without its header: a model for each type an operation reads. -/
def apiModels (b : Binding) (nm : Named) (a : Api) : String :=
  let models := a.ops.foldl (fun acc o => modelsIn nm o.fronted.start.inTy acc) []
  let head := [s!"\"\"\"What the API of {b.package} reads, as Pydantic models of its JSON.", "",
    "A model holds the JSON form of a type, and takes whatever the library's codec might. The codec reads every input",
    "after its model, and alone decides what a value is.", "\"\"\"", "",
    "import typing as _t", "", "import pydantic as _p", "", "",
    "class _Model(_p.BaseModel):", "    model_config = _p.ConfigDict(strict=True)", "", "",
    "class _MapEntry(_Model):", "    \"\"\"An entry of a map whose keys aren't text.\"\"\"", "", "    key: _t.Any", "    value: _t.Any"]
  let adapters := ["# The model of each operation's input, by its flow.", "input_adapters: dict[str, _p.TypeAdapter] = {"]
    ++ a.ops.map (fun o => s!"    {pyString o.fronted.flow.name}: _p.TypeAdapter({modelType nm o.fronted.start.inTy}),") ++ ["}"]
  "\n".intercalate head ++ "\n"
    ++ String.join (models.map (fun (_, lines) => "\n\n" ++ "\n".intercalate lines ++ "\n"))
    ++ "\n\n" ++ "\n".intercalate adapters ++ "\n"

/-- What `api.py` holds whatever its operations are. -/
def apiHelpers : String := r#"
_JSON = "application/json"
_TEXT = "text/plain"


class _Refused(Exception):
    """The request is refused, with this reply."""

    def __init__(self, reply: Response) -> None:
        super().__init__(reply.status_code)
        self.reply = reply


def _reply(status: int, j: Any) -> Response:
    return Response(content=codec.dumps(j), status_code=status, media_type=_JSON)


def _problem(status: int, kind: str, where: list, message: str) -> Response:
    """What is wrong with a request, in the shape FastAPI gives its own refusals."""
    return _reply(status, {"detail": [{"type": kind, "loc": where, "msg": message}]})


async def _sent(request: Request) -> tuple[str, bytes]:
    """The request's content type, without its parameters, and its bytes."""
    return request.headers.get("content-type", "").split(";")[0].strip().lower(), await request.body()


def _wants_text(request: Request, kind: str) -> bool:
    """Whether the reply is plain text. The Accept header decides when it names one of text and JSON. When it names
    neither or both, the reply is in the request's own content type."""
    named = {part.split(";")[0].strip().lower() for part in request.headers.get("accept", "").split(",")}
    text, structured = bool(named & {_TEXT, "text/*"}), bool(named & {_JSON, "application/*"})
    return text if text != structured else kind == _TEXT


def _bounded(number: str) -> float:
    """Refuses a number with an exponent of five digits or more. The library would read it exactly, and that takes
    time that grows with the square of the exponent: a few bytes from anyone could hold a worker for a minute."""
    if len(number.lower().partition("e")[2].lstrip("+-")) > 4:
        raise ValueError(f"the exponent of {number[:40]} is too large for a request")
    return 0.0


def _loads(text: str, where: list) -> Any:
    try:
        j = codec.loads(text)
        json.loads(text, parse_float=_bounded)
        return j
    except (ValueError, RecursionError) as fault:
        raise _Refused(_problem(422, "json_invalid", where, f"it isn't JSON the flow can read: {fault}")) from None


def _decoded(data: bytes) -> str:
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError as fault:
        raise _Refused(_problem(422, "string_unicode", ["body"], f"the body isn't UTF-8: {fault}")) from None


def _modelled(flow: str, data: bytes) -> None:
    """Holds a JSON body to the model of the flow's input."""
    try:
        api_models.input_adapters[flow].validate_json(data)
    except ValidationError as fault:
        found = json.loads(fault.json(include_url=False, include_context=False, include_input=False))
        raise _Refused(_reply(422, {"detail": [{**one, "loc": ["body", *one["loc"]]} for one in found]})) from None


def _query(request: Request, name: str, required: bool, as_json: bool) -> Any:
    """What a query parameter gives its field, as JSON. A field that needn't be given is null without it."""
    value = request.query_params.get(name)
    if value is None:
        if required:
            raise _Refused(_problem(422, "missing", ["query", name], "Field required"))
        return None
    return _loads(value, ["query", name]) if as_json else value


def _input(request: Request, sent: tuple[str, bytes], flow: str, content: str | None, query: tuple) -> Any:
    """The flow's input as JSON, from a body of JSON, or from a body of plain text and the query."""
    kind, data = sent
    if kind == _JSON:
        j = _loads(_decoded(data), ["body"])
        _modelled(flow, data)
        return j
    if kind == _TEXT and content is not None:
        text = _decoded(data)
        j = {name: _query(request, name, required, as_json) for name, required, as_json in query}
        # One final newline is the sender's, as a shell's echo adds one.
        j[content] = text[:-1] if text.endswith("\n") else text
        _modelled(flow, codec.dumps(j).encode("utf-8"))
        return j
    takes = f"{_JSON} or {_TEXT}" if content is not None else _JSON
    raise _Refused(_problem(415, "content_type", ["header", "content-type"], f"the operation takes {takes}, and this is {kind or 'not said'}"))


def _finish(rest: Rest, as_text: bool, plain: dict[str, str], fails: frozenset[str], quiet: frozenset[tuple[str, str]]) -> Response:
    """How the run rested, as a reply. A quiet handoff has nothing to say: it is an acknowledgement."""
    match rest:
        case HandedOff(flow=flow, node=node) if (flow, node) in quiet:
            return Response(status_code=204)
        case Ended(case=case):
            j = codec.rest_to_json(rest)
            if case in fails:
                return _reply(400, j)
            field = plain.get(case) if as_text else None
            if field is not None:
                return Response(content=j["value"][field].encode("utf-8"), status_code=200, media_type=_TEXT)
            return _reply(200, j)
        case HandedOff() | Waiting():
            return _reply(202, codec.rest_to_json(rest))
    return _reply(501, codec.rest_to_json(rest))


def _serve(request: Request, sent: tuple[str, bytes], run: Callable[[Any], Rest], flow: str, start: str, content: str | None,
           query: tuple, plain: dict[str, str], fails: frozenset[str], quiet: frozenset[tuple[str, str]]) -> Response:
    """Reads the flow's input from the request, runs the flow through the library, and replies with how it rested."""
    try:
        input = codec.INPUT_FROM_JSON[(flow, start)](_input(request, sent, flow, content, query))
    except _Refused as refused:
        return refused.reply
    except (ValueError, RecursionError) as fault:
        return _problem(422, "value_error", ["body"], str(fault))
    try:
        rest = run(input)
    except ContractBroken as fault:
        return _problem(422, "value_error", ["body"], str(fault))
    except NotImplementedError as fault:
        return _problem(501, "not_implemented", [], str(fault))
    return _finish(rest, _wants_text(request, sent[0]), plain, fails, quiet)
"#

/-- `api.py`, without its header: the application, and a route for each operation. -/
def apiModule (b : Binding) (a : Api) (version : String) : String :=
  let modules := sortedNames (a.ops.map (fun o => s!"{flowModuleName o.fronted.flow} as {cliFlowModule o.fronted.flow}"))
  let head := [s!"\"\"\"The API of {b.package}, as its binding gives it.", "",
    "Only this module and api_models know of content types and statuses, and only they need FastAPI installed. Each route",
    "reads its flow's input, runs the flow through the library, and replies with how the run rested. The description",
    "the application serves is openapi.json, which the generator wrote from the flow's types.", "\"\"\"", "",
    "from __future__ import annotations", "",
    "import json", "from importlib import resources", "from typing import Annotated, Any, Callable", "",
    "from fastapi import Depends, FastAPI, Request, Response", "from pydantic import ValidationError", "",
    "from . import api_models, codec"] ++ modules.map (fun m => s!"from . import {m}")
    ++ ["from ._runtime import ContractBroken, Ended, HandedOff, Rest, Waiting", ""]
  let application := [s!"app = FastAPI(title={pyString a.title}, version={pyString version})", "", "",
    "def _description() -> dict[str, Any]:",
    "    \"\"\"The description the generator wrote. The application serves it, and derives none of its own.\"\"\"",
    "    if app.openapi_schema is None:",
    s!"        text = resources.files({pyString b.package}).joinpath(\"openapi.json\").read_text(encoding=\"utf-8\")",
    "        app.openapi_schema = json.loads(text)",
    "    return app.openapi_schema", "", "",
    "app.openapi = _description  # type: ignore[method-assign]"]
  let pyBool := fun (x : Bool) => if x then "True" else "False"
  let route := fun (o : ApiOp) =>
    let f := o.fronted.flow
    let op := o.fronted.operation
    let query := o.query.map (fun (g, t) => s!"({pyString g}, {pyBool t.optOf?.isNone}, {pyBool (switchKind (unOpt t) != .text)})")
    let tuple := fun (xs : List String) => match xs with
      | [] => "()"
      | [x] => s!"({x},)"
      | _ => s!"({", ".intercalate xs})"
    let plain := "{" ++ ", ".intercalate (op.plain.map (fun (c, g) => s!"{pyString c}: {pyString g}")) ++ "}"
    let frozen := fun (xs : List String) => if xs.isEmpty then "frozenset()" else "frozenset({" ++ ", ".intercalate xs ++ "})"
    [s!"@app.post({pyString o.path}, operation_id={pyString o.function})",
     s!"def {o.function}(request: Request, sent: Annotated[tuple[str, bytes], Depends(_sent)]) -> Response:",
     s!"    \"\"\"Runs the flow {f.name}.\"\"\"",
     s!"    return _serve(request, sent, {cliFlowModule f}.run, {pyString f.name}, {pyString o.fronted.start.name}, "
       ++ s!"{(op.content.map pyString).getD "None"},",
     s!"                  {tuple query}, {plain}, {frozen (op.fails.map pyString)},",
     s!"                  {frozen (o.fronted.quiet.map (fun (g, n) => s!"({pyString g}, {pyString n})"))})"]
  "\n".intercalate head ++ "\n\n" ++ trimmed apiHelpers ++ "\n\n\n" ++ "\n".intercalate application ++ "\n"
    ++ String.join (a.ops.map (fun o => "\n\n" ++ "\n".intercalate (route o) ++ "\n"))

/-- What `pyproject.toml` gains for an API: its dependencies as groups, and the description as the package's data. -/
def apiProject (b : Binding) (a : Option Api) : List String × List String :=
  match a with
  | none => ([], [])
  | some _ => (["", "[project.optional-dependencies]", "api = [\"fastapi>=0.128,<1\"]", "api-tests = [\"httpx2>=2,<3\"]"],
               ["", "[tool.setuptools.package-data]", s!"{b.package} = [\"openapi.json\"]"])

/-- `tests/fixtures/api/<package>.json`: for each run fixture of each operation's flow, how it is sent and what the
reply must be. A run is sent as JSON and, where content is named, as plain text, each with and without an `Accept`
that asks for the other. A flow that needs a body or a provided interface has no case. -/
def apiFixtures (flows : List Flow) (a : Api) (runs : List (String × Json)) : Json :=
  let cases := a.ops.flatMap (fun o =>
    let f := o.fronted.flow
    let op := o.fronted.operation
    let needs := flowNeeds flows f
    let all := if needs.supplied || needs.provided then []
      else ((((runs.lookup f.name).getD .null).getObjValAs? (Array Json) "cases").toOption.getD #[]).toList
    all.flatMap (fun run =>
      let name := (run.getObjValAs? String "name").toOption.getD ""
      let input := (run.getObjVal? "in").toOption.getD .null
      let rest := (run.getObjVal? "rest").toOption.getD .null
      let word := fun (j : Json) (k : String) => (j.getObjValAs? String k).toOption
      -- The status, and the plain text where the ending has a plain field: `none` where the rest doesn't say which
      -- of two handoffs it is.
      let expected : Option (Nat × Option Json) :=
        match word rest "handedOff", word rest "case" with
        | some node, _ =>
          let named := o.fronted.handoffs.filter (·.2.toLower == node.toLower)
          if !named.isEmpty && named.all o.fronted.quiet.contains then some (204, none)
          else if named.any o.fronted.quiet.contains then none
          else some (202, none)
        | none, some case_ =>
          if (word rest "ended").isNone then some (501, none)
          else if op.fails.contains case_ then some (400, none)
          else some (200, (op.plain.lookup case_).bind (fun g => (rest.getObjVal? "value").toOption.bind (fun v => (v.getObjVal? g).toOption)))
        | none, none => some (if (rest.getObjVal? "waiting").isOk then 202 else 501, none)
      match expected with
      | none => []
      | some (status, plain) =>
        let sent := fun (suffix contentType : String) (query : List (String × Json)) (body : String) (accept : Option String) (asText : Bool) =>
          Json.mkObj ([("name", Json.str s!"{f.name}-{name}-{suffix}"), ("path", .str o.path), ("contentType", .str contentType),
            ("query", Json.mkObj query), ("body", .str body), ("accept", (accept.map Json.str).getD .null), ("status", .num status)]
            ++ [if status == 204 then ("nothing", Json.bool true)
                else match (if asText then plain else none) with
                  | some p => ("plain", p)
                  | none => ("json", rest)])
        let fieldsOf : List (String × Json) := match input with
          | .obj kvs => kvs.toList
          | _ => []
        let content := op.content.bind (fun g => word input g)
        let query := o.query.filterMap (fun (g, t) =>
          match (input.getObjVal? g).toOption.getD .null with
          | .null => none
          | .str s => some (g, if switchKind (unOpt t) == .text then Json.str s else Json.str (Json.str s).compress)
          | v => some (g, Json.str v.compress))
        -- Text can carry the run only when the query carries every other field the input has.
        let carried := fieldsOf.all (fun (g, v) => some g == op.content || v == .null || query.any (·.1 == g))
        [sent "json" "application/json" [] input.compress none false,
         sent "json-accept-text" "application/json" [] input.compress (some "text/plain") true]
        ++ (match content with
            | some t => if carried then [sent "text" "text/plain" query t none true,
                                         sent "text-accept-json" "text/plain" query t (some "application/json") false] else []
            | none => [])))
  Json.mkObj [("api", .str a.title), ("cases", .arr cases.toArray)]

/-- `tests/test_api.py`: the application, held to its cases. The test compares, and decides nothing. -/
def apiTestModule (b : Binding) (fixtures : Json) : String :=
  let head := r#"import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
"# ++ s!"\nfrom {b.package} import codec  # noqa: E402\n\ntry:\n    from fastapi.testclient import TestClient\n\n"
    ++ s!"    from {b.package} import api\nexcept (ImportError, RuntimeError):  # the test client says a missing httpx2 with a RuntimeError\n    TestClient = None\n\n"
    ++ s!"SOURCE = Path(__file__).resolve().parents[1] / \"src\" / {pyString b.package}\n"
    ++ s!"FIXTURES = Path(__file__).parent / \"fixtures\" / \"api\" / {pyString s!"{b.package}.json"}\n"
    ++ "CASES = {case[\"name\"]: case for case in codec.loads(FIXTURES.read_text(encoding=\"utf-8\"))[\"cases\"]}\n" ++ r#"

@unittest.skipIf(TestClient is None, "FastAPI and httpx2 aren't installed: pip install '.[api,api-tests]'")
class ApiTest(unittest.TestCase):
    """The API, held to the cases Lean derived from its flows' run fixtures: what is sent, the status, and the body."""

    def setUp(self) -> None:
        self.client = TestClient(api.app)

    def check(self, name: str) -> None:
        case = CASES[name]
        headers = {"content-type": case["contentType"]}
        if case["accept"] is not None:
            headers["accept"] = case["accept"]
        reply = self.client.post(case["path"], params=case["query"], content=case["body"].encode("utf-8"), headers=headers)
        self.assertEqual(reply.status_code, case["status"], reply.text)
        if "plain" in case:
            self.assertEqual(reply.headers["content-type"].split(";")[0], "text/plain")
            self.assertEqual(reply.content, case["plain"].encode("utf-8"))
        elif "json" in case:
            self.assertEqual(reply.headers["content-type"], "application/json")
            self.assertEqual(codec.dumps(codec.loads(reply.text)), codec.dumps(case["json"]))
        else:
            self.assertEqual(reply.content, b"")

    def test_the_description_served_is_the_one_generated(self) -> None:
        reply = self.client.get("/openapi.json")
        self.assertEqual(reply.status_code, 200)
        self.assertEqual(reply.json(), json.loads((SOURCE / "openapi.json").read_text(encoding="utf-8")))

    def test_each_path_described_has_its_route_and_no_other(self) -> None:
        described = {(path, method.upper()) for path, item in api.app.openapi()["paths"].items() for method in item}
        routed = {(route.path, method) for route in api.app.routes for method in getattr(route, "methods", None) or ()
                  if getattr(route, "endpoint", None) is not None and route.endpoint.__module__ == api.__name__}
        self.assertEqual(routed, described)
        for path, item in api.app.openapi()["paths"].items():
            for operation in item.values():
                names = {route.name for route in api.app.routes if getattr(route, "path", None) == path}
                self.assertIn(operation["operationId"], names)

    def test_the_documentation_page_loads(self) -> None:
        self.assertEqual(self.client.get("/docs").status_code, 200)

    def test_a_body_of_another_content_type_is_refused(self) -> None:
        for path in api.app.openapi()["paths"]:
            reply = self.client.post(path, content=b"a=b", headers={"content-type": "application/x-www-form-urlencoded"})
            self.assertEqual(reply.status_code, 415, reply.text)
            self.assertEqual(reply.json()["detail"][0]["loc"], ["header", "content-type"])

    def test_a_number_with_a_huge_exponent_is_refused_unread(self) -> None:
        for path in api.app.openapi()["paths"]:
            reply = self.client.post(path, content=b"[1e2000000]", headers={"content-type": "application/json"})
            self.assertEqual(reply.status_code, 422, reply.text)
            self.assertIn("exponent", reply.json()["detail"][0]["msg"])

    def test_a_body_that_is_no_json_is_refused(self) -> None:
        for path in api.app.openapi()["paths"]:
            for body in (b"{", b"\xff", b""):
                reply = self.client.post(path, content=body, headers={"content-type": "application/json"})
                self.assertEqual(reply.status_code, 422, reply.text)
                self.assertTrue(reply.json()["detail"][0]["msg"])
"#
  let cases := ((fixtures.getObjValAs? (Array Json) "cases").toOption.getD #[]).toList.filterMap (fun k => (k.getObjValAs? String "name").toOption)
  let taken := ["check", "setUp", "client", "test_the_description_served_is_the_one_generated", "test_each_path_described_has_its_route_and_no_other",
    "test_the_documentation_page_loads", "test_a_body_of_another_content_type_is_refused", "test_a_body_that_is_no_json_is_refused", "test_a_number_with_a_huge_exponent_is_refused_unread"]
  let methods := distinct (cases.map (fun n => s!"test_{snake n}")) taken
  head ++ String.join ((methods.zip cases).map (fun (m, n) => s!"\n    def {m}(self) -> None:\n        self.check({pyString n})\n"))
    ++ "\n\nif __name__ == \"__main__\":\n    unittest.main()\n"

end Emit
