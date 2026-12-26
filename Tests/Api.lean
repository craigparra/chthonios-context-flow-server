import Tests.OpenApi
open Tests Flow

/-! A flow as an API: the application `flow emit` writes, its models, and the cases its tests are given. -/
namespace Tests.Api
open Tests.Emit (has)
open Tests.Binding (text)
open Tests.Cli (op names command echoOp casesOf caseOf refusalsOf part word)
open Tests.OpenApi (api emit echo fields)
open Lean (Json)

def run : IO Unit := do
  let plainFiles := (← emit "examples/fading-echo.json" "echo-text" "fading_echo" []).toOption.getD []
  let withCommand := (← emit "examples/fading-echo.json" "echo-text" "fading_echo" [command "fading-echo" echoOp]).toOption.getD []
  let files := (← emit "examples/fading-echo.json" "echo-text" "fading_echo" [command "fading-echo" echoOp, api "Fading \"echo\"" [echoOp]]).toOption.getD []
  let app := text files "src/fading_echo/api.py"
  let models := text files "src/fading_echo/api_models.py"
  expectEq "an API adds its description, its application, its models, its cases and its tests, and nothing else"
    ((files.map (·.path)).filter (fun p => !withCommand.any (·.path == p)))
    ["src/fading_echo/api.py", "src/fading_echo/api_models.py", "src/fading_echo/openapi.json", "tests/fixtures/api/fading_echo.json", "tests/test_api.py"]
  check "every other file but the project's and the manifest is the same bytes with an API as without"
    (withCommand.all (fun f => ["pyproject.toml", "flow-manifest.json", "flow-directions.json"].contains f.path
      || (files.find? (·.path == f.path)).map (·.content) == some f.content))
  for part in ["from fastapi import", "@app.post(\"/echo-text\", operation_id=\"echo_text\")", "def echo_text(request: Request",
      "_flow_echo_text.run", "\"echo-text\", \"split-text\"", "{\"Spoken\": \"text\"}", "(\"echo-words\", \"silent\")",
      "app = FastAPI(title=\"Fading \\\"echo\\\"\"", "openapi.json", "app.openapi = ", "(\"delimiter\", False, False)"] do
    check s!"the echo's application holds {part}" (has app part)
  check "the application names no type of types.py" (!has app "SplitTextInput" && !has app "from .types")
  for part in ["import pydantic as _p", "class SplitTextInput(_Model):", "    text: str", "    separator: str | None = None",
      "input_adapters", "\"echo-text\": _p.TypeAdapter(SplitTextInput)"] do
    check s!"the echo's models hold {part}" (has models part)
  for f in files do
    if has f.path "src/" && !has f.path "api" then
      check s!"{f.path} knows nothing of an API" (!has f.content "fastapi" && !has f.content "pydantic" && !has f.content "status_code" && !has f.content "text/plain")
  let project := text files "pyproject.toml"
  check "pyproject.toml has the API's dependencies as groups, and the description as data"
    (has project "[project.optional-dependencies]\napi = [\"fastapi>=0.128,<1\"]\napi-tests = [\"httpx2>=2,<3\"]\n"
      && has project "[tool.setuptools.package-data]\nfading_echo = [\"openapi.json\"]\n" && has project "[project.scripts]")
  check "and has none without an API" (!has (text withCommand "pyproject.toml") "optional-dependencies" && !has (text plainFiles "pyproject.toml") "package-data")
  check "the tests are skipped by name where FastAPI isn't installed" (has (text files "tests/test_api.py") "skipIf" && has (text files "tests/test_api.py") "api-tests")
  -- The cases
  let path := "tests/fixtures/api/fading_echo.json"
  let named := (casesOf files path).map (fun c => word c "name")
  check "each run is sent as JSON and as text" (named.any (fun n => has n "-json") && named.any (fun n => has n "-text"))
  let spoken := (casesOf files path).filter (fun c => word c "status" == "200")
  let silent := (casesOf files path).filter (fun c => word c "status" == "204")
  check "a run that ends is a 200" (!spoken.isEmpty)
  check "text sent is text back, and JSON sent is JSON back"
    (spoken.all (fun c => if has (word c "name") "-text\"" then word c "plain" != "absent" else if has (word c "name") "-json\"" then word c "json" != "absent" else true))
  check "an Accept header turns each around"
    (spoken.any (fun c => word c "contentType" == "\"application/json\"" && word c "accept" == "\"text/plain\"" && word c "plain" != "absent")
      && spoken.any (fun c => word c "contentType" == "\"text/plain\"" && word c "accept" == "\"application/json\"" && word c "json" != "absent"))
  check "the empty echo is a 204 with nothing" (!silent.isEmpty && silent.all (fun c => word c "nothing" == "true"))
  check "a text case carries the other fields in its query" ((casesOf files path).any (fun c => has (word c "query") "delimiter"))
  -- Models by type
  let taken := (← fields "fields" (op "fields" [("fails", names ["Refused"])])).toOption.getD []
  let fmodels := text taken "src/fields_pkg/api_models.py"
  for part in ["flag: bool", "count: int | float | str | None = None", "items: list[str]", "maxLines: int | float | str"] do
    check s!"a model holds {part}" (has fmodels part)
  -- What every API refuses, whatever its flows mean: the same in every language
  let refused := (refusalsOf files path).map (fun c => (word c "name", word c "method", word c "contentType", word c "status"))
  expectEq "the echo's API refuses another method, another content type, what isn't JSON, numbers too large to read, what isn't its input, and a path it hasn't"
    refused [("\"echo-text-get\"", "\"GET\"", "null", "405"),
             ("\"echo-text-another-content-type\"", "\"POST\"", "\"application/x-www-form-urlencoded\"", "415"),
             ("\"echo-text-not-json\"", "\"POST\"", "\"application/json\"", "422"),
             ("\"echo-text-empty\"", "\"POST\"", "\"application/json\"", "422"),
             ("\"echo-text-huge-exponent\"", "\"POST\"", "\"application/json\"", "422"),
             ("\"echo-text-long-number\"", "\"POST\"", "\"application/json\"", "422"),
             ("\"echo-text-not-the-input\"", "\"POST\"", "\"application/json\"", "422"),
             ("\"no-such-route\"", "\"POST\"", "\"application/json\"", "404")]
  check "a number too large is in a field the flow hasn't, of an input it would take"
    ((refusalsOf files path).any (fun c => word c "name" == "\"echo-text-long-number\"" && has (word c "body") "x-unread" && has (word c "body") "text"))
  check "an operation that takes no text refuses text" ((refusalsOf taken "tests/fixtures/api/fields_pkg.json").any (fun c =>
    word c "name" == "\"fields-text\"" && word c "status" == "415"))
  check "Python's tests send each refusal" (has (text files "tests/test_api.py") "def test_refusals(self)")
  check "a failing ending's case is a 400" ((casesOf taken "tests/fixtures/api/fields_pkg.json").any (fun c => word c "status" == "400"))
  check "a JSON-only operation has no text case" (!(casesOf taken "tests/fixtures/api/fields_pkg.json").any (fun c => word c "contentType" == "\"text/plain\""))
  -- A field named as a type the annotations use can't keep its name: `str: str | None = None` would read None as the type.
  let typed := text ((← emit "Tests/data/cli-fields.json" "typed" "p" [api "T" [op "typed"]]).toOption.getD []) "src/p/api_models.py"
  check "a field named str, int or list has another name in its model, and its own in JSON"
    (has typed "alias=\"str\"" && has typed "alias=\"int\"" && has typed "alias=\"list\"" && !has typed "    str: " && !has typed "    int: " && !has typed "    list: " && has typed "    name: str")
  check "the application refuses a number whose exponent is beyond any value's, before the library reads it" (has app "def _bounded(" && has app "parse_float=_bounded")
  check "and its tests send one" (has (text files "tests/test_api.py") "1e2000000")
  for builtin in ["open", "super", "type"] do
    let named := (← emit "Tests/data/cli-fields.json" builtin "p" [api "T" [op builtin]]).toOption.getD []
    check s!"a flow named {builtin} has a route that leaves the builtin" (has (text named "src/p/api.py") s!"def {builtin}_" && !has (text named "src/p/api.py") s!"def {builtin}(")

end Tests.Api
