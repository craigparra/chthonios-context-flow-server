import Tests.Cli
open Tests Flow

/-! A flow as an API: what a binding's API is checked against, and the OpenAPI description `flow emit` writes. -/
namespace Tests.OpenApi
open Tests.Emit (has)
open Tests.Binding (binding profile py read text)
open Tests.Cli (op names command echoOp)
open Lean (Json)

def api (name : String) (ops : List Json) : Json := Json.mkObj [("kind", .str "api"), ("name", .str name), ("operations", .arr ops.toArray)]

/-- The package of `flow` in `path`, bound with the interfaces given, and a profile that builds both kinds. -/
def emit (path flow package : String) (interfaces : List Json) : IO (Except String (List Emit.File)) := do
  let flows ← Tests.Review.flowsOf path
  let file ← Tests.Emit.readFile path
  pure (do
    let b ← read (binding [("binding", .str "b"), ("flow", .str flow), ("package", .str package), ("exports", .null), ("bodies", .null),
      ("interfaces", if interfaces.isEmpty then .null else .arr interfaces.toArray)]
      (profile [("provides", .null), ("bodies", .null), ("command", py "argparse" "command"), ("api", py "fastapi" "api")]))
    Emit.package file flows flow b "sound")

def echo (o : Json := echoOp) (title : String := "Fading echo") : IO (Except String (List Emit.File)) :=
  emit "examples/fading-echo.json" "echo-text" "fading_echo" [api title [o]]
def fields (name : String) (o : Json) : IO (Except String (List Emit.File)) := emit "Tests/data/cli-fields.json" name "fields_pkg" [api "Fields" [o]]

def doc (files : List Emit.File) (package : String) : Json := (Json.parse (text files s!"src/{package}/openapi.json")).toOption.getD .null
/-- What is at a path of names in a JSON value, as compact text, or `absent`. -/
def at_ (j : Json) (path : List String) : String :=
  match path.foldl (fun (acc : Option Json) k => acc.bind (fun v => (v.getObjVal? k).toOption)) (some j) with
  | some v => v.compress
  | none => "absent"
def keys (j : Json) (path : List String) : List String :=
  match path.foldl (fun (acc : Option Json) k => acc.bind (fun v => (v.getObjVal? k).toOption)) (some j) with
  | some (.obj kvs) => kvs.toList.map (·.1)
  | _ => []

def run : IO Unit := do
  let files := (← echo).toOption.getD []
  let d := doc files "fading_echo"
  let post := ["paths", "/echo-text", "post"]
  expectEq "the document is OpenAPI 3.1" (at_ d ["openapi"]) "\"3.1.0\""
  expectEq "its title is the API's name" (at_ d ["info", "title"]) "\"Fading echo\""
  check "its version is the package's" (has (at_ d ["info", "version"]) "0.0.0+")
  expectEq "one path, named as the flow" (keys d ["paths"]) ["/echo-text"]
  expectEq "its operation is named as its route" (at_ d (post ++ ["operationId"])) "\"echo_text\""
  expectEq "it takes JSON, and plain text where content is named" (keys d (post ++ ["requestBody", "content"])) ["application/json", "text/plain"]
  expectEq "the JSON is the flow's input, by its name in types.py" (at_ d (post ++ ["requestBody", "content", "application/json", "schema"]))
    "{\"$ref\":\"#/components/schemas/SplitTextInput\"}"
  let parameters := match (Json.parse (at_ d (post ++ ["parameters"]))).toOption with
    | some (.arr ps) => ps.toList
    | _ => []
  expectEq "the other fields are query parameters, and the content field is none"
    (parameters.map (fun p => (at_ p ["name"], at_ p ["in"], at_ p ["required"])))
    [("\"delimiter\"", "\"query\"", "false"), ("\"separator\"", "\"query\"", "false")]
  expectEq "the statuses the echo can give: it ends, it is quiet, and what any operation can say"
    (keys d (post ++ ["responses"])) ["200", "204", "415", "422", "501"]
  expectEq "a 200 is JSON, or plain text for an ending with a plain field" (keys d (post ++ ["responses", "200", "content"])) ["application/json", "text/plain"]
  check "the JSON of a 200 is the rest: the node, the case and its value"
    (has (at_ d (post ++ ["responses", "200", "content", "application/json", "schema"])) "\"ended\":{\"const\":\"echo\"}"
      && has (at_ d (post ++ ["responses", "200", "content", "application/json", "schema"])) "\"case\":{\"const\":\"Spoken\"}")
  expectEq "a 204 has no body" (keys d (post ++ ["responses", "204"])) ["description"]
  check "the input's schema has its fields, and needs the ones that aren't optional"
    (has (at_ d ["components", "schemas", "SplitTextInput", "required"]) "\"text\""
      && !has (at_ d ["components", "schemas", "SplitTextInput", "required"]) "separator")
  check "the document says what made it" (at_ d ["x-generated"] != "absent")
  -- Without quiet, a handoff is a rest
  let loud := doc ((← echo (op "echo-text" [("content", .str "text")])).toOption.getD []) "fading_echo"
  expectEq "without quiet there is no 204, and a handoff is a 202" (keys loud (post ++ ["responses"])) ["200", "202", "415", "422", "501"]
  expectEq "without a plain field a 200 is JSON" (keys loud (post ++ ["responses", "200", "content"])) ["application/json"]
  let jsonOnly := doc ((← echo (op "echo-text")).toOption.getD []) "fading_echo"
  expectEq "without content a request is JSON, and has no parameters"
    (keys jsonOnly (post ++ ["requestBody", "content"]), at_ jsonOnly (post ++ ["parameters"])) (["application/json"], "absent")
  -- A title is free text, and is only ever quoted
  let odd := doc ((← echo echoOp "A \"title\" with a \\ and é").toOption.getD []) "fading_echo"
  expectEq "a title with a quote and a backslash is the title" (at_ odd ["info", "title"]) (Json.str "A \"title\" with a \\ and é").compress
  -- Each type's schema
  let taken := doc ((← fields "fields" (op "fields" [("fails", names ["Refused"])])).toOption.getD []) "fields_pkg"
  let prop := fun (f : String) => at_ taken ["components", "schemas", "TakeInput", "properties", f]
  expectEq "a Bool" (prop "flag") "{\"type\":\"boolean\"}"
  check "an optional Int is an integer, its digits as text, or null" (has (prop "count") "\"type\":\"integer\"" && has (prop "count") "\"type\":\"null\"" && has (prop "count") "pattern")
  expectEq "a list of Text" (prop "items") "{\"items\":{\"type\":\"string\"},\"type\":\"array\"}"
  expectEq "a failing ending is a 400, and not a 200"
    (has (at_ taken ["paths", "/fields", "post", "responses", "400"]) "Refused", has (at_ taken ["paths", "/fields", "post", "responses", "200"]) "Refused") (true, false)
  expectEq "a scalar's schema is its JSON form" ((Flow.scalarSchema .decimal).compress, (Flow.scalarSchema .int8).compress, (Flow.scalarSchema .instant).compress)
    ("{\"format\":\"decimal\",\"type\":\"string\"}", "{\"maximum\":127,\"minimum\":-128,\"type\":\"integer\"}", "{\"format\":\"date-time\",\"type\":\"string\"}")
  check "every scalar has a schema of its own form" (Scalar.all.all (fun s => (Flow.scalarSchema s).compress != "{}"))
  check "a 64-bit integer may be its digits as text" (has (Flow.scalarSchema .uint64).compress "pattern" && has (Flow.scalarSchema .uint64).compress "18446744073709551615")
  let nested : Ty := .record (.cons "r" (.opt (.union (.cons "A" Ty.unit (.cons "B" (.record (.cons "n" .int .nil)) .nil)))) .nil)
  let written := (Flow.tySchema Flow.inPlace nested).compress
  check "a schema written in place refers to nothing"
    (!has written "$ref" && has written "\"const\":\"B\"" && has written "\"type\":\"null\"")
  -- What is refused, each by name
  expectError "content with a needed field that fits no query parameter" (← fields "fields" (op "fields" [("content", .str "note")])) ["note", "items", "query"]
  expectError "content that isn't text, as a command's is refused" (← fields "fields" (op "fields" [("content", .str "items")])) ["items", "Text"]
  expectError "a quiet node that is no handoff" (← echo (op "echo-text" [("quiet", names ["echo-words/join"])])) ["echo-words/join", "handoff"]
  -- Beside a command, and without one
  let plainFiles := (← emit "examples/fading-echo.json" "echo-text" "fading_echo" []).toOption.getD []
  let withCommand := (← emit "examples/fading-echo.json" "echo-text" "fading_echo" [command "fading-echo" echoOp]).toOption.getD []
  check "a binding with no API has no description" (!plainFiles.isEmpty && !plainFiles.any (fun f => has f.path "openapi") && !withCommand.any (fun f => has f.path "openapi"))
  for builtin in ["open", "super", "type"] do
    let flows := (← emit "Tests/data/cli-fields.json" builtin "p" [api "T" [op builtin]]).toOption.getD []
    check s!"a flow named {builtin} has a route that leaves the builtin" (has (at_ (doc flows "p") ["paths", s!"/{builtin}", "post", "operationId"]) s!"{builtin}_")

end Tests.OpenApi
