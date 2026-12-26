import Tests.RsCli
import Tests.OpenApi
open Tests Flow

/-! A flow as an API in Rust: the router `flow emit` writes for a binding's API, its description, and its tests. -/
namespace Tests.RsApi
open Tests.Review (flowsOf)
open Tests.Emit (readFile has)
open Tests.RsEmit (text)
open Tests.Cli (op names command casesOf)
open Tests.OpenApi (api at_)
open Tests.RsCli (rs emit echoOp panics)
open Lean (Json)

/-- A profile's two layers. -/
def both : List (String × Json) := [("command", rs "clap" "command"), ("api", rs "axum" "api")]

def echo (interfaces : List Json := [api "Fading \"echo\"" [echoOp]]) : IO (Except String (List Emit.File)) :=
  emit "examples/fading-echo.json" "echo-text" "fading-echo" interfaces both
def fields (name : String) (o : Json) : IO (Except String (List Emit.File)) :=
  emit "Tests/data/cli-fields.json" name "fields-pkg" [api "Fields" [o]] both

def doc (files : List Emit.File) : Json := (Json.parse (text files "src/openapi.json")).toOption.getD .null

def run : IO Unit := do
  let library := (← emit "examples/fading-echo.json" "echo-text" "fading-echo" [] []).toOption.getD []
  let withCommand := (← echo [command "fading-echo" echoOp]).toOption.getD []
  let files := (← echo [command "fading-echo" echoOp, api "Fading \"echo\"" [echoOp]]).toOption.getD []
  let alone := (← echo).toOption.getD []
  let app := text files "src/api.rs"
  check "a binding with an API gives api.rs" (!app.isEmpty)
  expectEq "an API adds its module, its description, its cases and its tests, and nothing else"
    ((files.map (·.path)).filter (fun p => !withCommand.any (·.path == p)))
    ["src/api.rs", "src/openapi.json", "tests/api.rs", "tests/fixtures/api/fading-echo.json"]
  expectEq "every other file but the package's, the library's root and the manifest is the same bytes with an API as without"
    ((withCommand.filter (fun f => !["Cargo.toml", "src/lib.rs", "flow-manifest.json", "flow-directions.json"].contains f.path
      && (files.find? (·.path == f.path)).map (·.content) != some f.content)).map (·.path)) []
  expectEq "an API without a command adds the same four files to the library, and no command"
    ((alone.map (·.path)).filter (fun p => !library.any (·.path == p)))
    ["src/api.rs", "src/openapi.json", "tests/api.rs", "tests/fixtures/api/fading-echo.json"]
  check "and the module is the same bytes with a command as without" (text alone "src/api.rs" == app && text alone "tests/api.rs" == text files "tests/api.rs")
  let digest := Emit.digestOf (← readFile "examples/fading-echo.json")
  for p in ["src/api.rs", "tests/api.rs"] do
    check s!"{p} starts with the line that says it is generated" ((text files p).startsWith (Emit.Rs.headerLine digest ++ "\n"))
  expectEq "the API's cases are the ones Python's API is held to, byte for byte"
    (text ((← echo [api "Fading echo" [echoOp]]).toOption.getD []) "tests/fixtures/api/fading-echo.json" == (← IO.FS.readFile "examples/emitted/fading-echo/tests/fixtures/api/fading_echo.json")) true
  expectEq "four cases for each of the echo's sixteen runs" (casesOf files "tests/fixtures/api/fading-echo.json").length 64
  for part in ["pub fn router<P, S>(provided: P, supplied: S) -> Router", "    P: Provided + Send + Sync + 'static,", "    S: Supplied + Send + Sync + 'static,",
      ".route(\"/openapi.json\", get(description))", ".route(\"/echo-text\", post(echo_text::<P, S>))", "async fn echo_text<P, S>(",
      ".fallback(elsewhere::<P, S>)", "(\"/echo-text\", true) => echo_text(State(given), headers, RawQuery(query), body).await,",
      "(\"/echo-text\", false) => not_allowed().await,", "(\"/openapi.json\", _) if method == Method::GET || method == Method::HEAD => description().await,",
      "json::bounded(text)", ".method_not_allowed_fallback(not_allowed)", "body: Result<Bytes, BytesRejection>,", "RawQuery(query): RawQuery,",
      "content: Some(\"text\"),", "Query { name: \"delimiter\", required: false, as_json: false },", "Query { name: \"separator\", required: false, as_json: false },",
      "plain: &[(\"Spoken\", \"text\")],", "fails: &[],", "quiet: &[(\"echo-words\", \"silent\")],",
      "let cx = Context::new(&given.provided, &given.supplied);", "let input = <types::SplitTextInput as Wire>::from_json(j)?;",
      "Ok(flows::echo_text::run(&input, &cx))", "pub const OPENAPI: &str = include_str!(\"openapi.json\");", "tokio::task::spawn_blocking(work)",
      "Ok(Err(lack @ Fault::NoBody { .. })) => problem(StatusCode::NOT_IMPLEMENTED,", "StatusCode::NO_CONTENT", "StatusCode::UNSUPPORTED_MEDIA_TYPE",
      "const JSON: &str = \"application/json\";"] do
    check s!"the echo's API holds {part}" (has app part)
  check "the content field is no query parameter" (!has app "Query { name: \"text\"")
  check "the module binds no port and has no main" (!has app "fn main" && !has app "TcpListener" && !has app "serve(listener" && !has app "bind(")
  check "the module holds nothing that panics, no serde, and never axum's Json" (!panics ((app.splitOn "#[cfg(test)]").headD "") && has app "#[cfg(test)]\nmod tests {" && !has app "serde" && !has app "axum::Json" && !has app "Json(")
  for f in files do
    if f.path.startsWith "src/" && !["src/api.rs", "src/lib.rs", "src/openapi.json"].contains f.path then
      check s!"{f.path} knows nothing of an API" (!has f.content "axum" && !has f.content "tokio" && !has f.content "crate::api" && !has f.content "StatusCode"
        && !has f.content "text/plain")
  let cargo := text files "Cargo.toml"
  check "axum and tokio are behind the feature api, which is on by default beside the command's"
    (has cargo "\n[features]\ndefault = [\"api\", \"cli\"]\napi = [\"dep:axum\", \"dep:tokio\"]\ncli = [\"dep:clap\"]\n"
      && has cargo "\naxum = { version = \"=0.8.9\", optional = true, default-features = false }\n"
      && has cargo "\ntokio = { version = \"=1.55.0\", optional = true, features = [\"rt\"] }\n")
  check "the tests' crates are pinned dev-dependencies"
    (cargo.endsWith "\n[dev-dependencies]\nhttp-body-util = \"=0.1.5\"\ntower = { version = \"=0.5.3\", features = [\"util\"] }\n")
  check "an API without a command has the one feature, and no binary and no clap"
    (has (text alone "Cargo.toml") "\n[features]\ndefault = [\"api\"]\napi = [\"dep:axum\", \"dep:tokio\"]\n\n[dependencies]\n"
      && !has (text alone "Cargo.toml") "clap" && !has (text alone "Cargo.toml") "[[bin]]")
  check "and a command without an API has no axum, no tokio and no dev-dependencies"
    (!has (text withCommand "Cargo.toml") "axum" && !has (text withCommand "Cargo.toml") "tokio" && !has (text withCommand "Cargo.toml") "dev-dependencies")
  check "the library has the module only with the feature"
    (has (text files "src/lib.rs") "#[cfg(feature = \"api\")]\npub mod api;\n#[cfg(feature = \"cli\")]\npub mod cli;\n"
      && has (text alone "src/lib.rs") "#[cfg(feature = \"api\")]\npub mod api;\n" && !has (text withCommand "src/lib.rs") "api")
  let tests := text files "tests/api.rs"
  for part in ["#![cfg(feature = \"api\")]", "api::router(common::Defaults, ::fading_echo::supplied::Bodies)", "fn cases() {",
      "each(\"api/fading-echo.json\", &|file, case| {", "described(&[(\"/echo-text\", \"echo_text\")]);", "let operations: [(&str, bool, &[&str]); 1] = [(\"/echo-text\", true, &[])];", "refused(&operations);",
      "tokio::runtime::Builder::new_current_thread()", "router().oneshot(request)", "use tower::ServiceExt;", "use http_body_util::BodyExt;"] do
    check s!"the API's tests hold {part}" (has tests part)
  check "the API's tests send each refusal Lean lists, and fail where there is none"
    (has tests "fn listed_refusals() {\n    listed(\"api/fading-echo.json\");\n}"
      && has tests "let listed = part(&file, \"refusals\").as_array().cloned().unwrap_or_default();\n    assert!(!listed.is_empty(), "
      && has tests "part(case, \"status\")" && has tests "send(word(\"method\"), word(\"path\"), &headers, word(\"body\").as_bytes())")
  check "the tests bind no port" (!has tests "TcpListener" && !has tests "127.0.0.1" && !has tests "localhost")
  check "a flow that needs nothing has no test without answers" (!has tests "without_answers")
  -- The description: the neutral module's, with the names Rust gives the types
  let d := doc files
  expectEq "the description has the binding's title, the package's version and what generated it"
    (at_ d ["info", "title"], (at_ d ["info", "version"]).startsWith "\"0.0.0+", at_ d ["x-generated", "graph"] == s!"\"{digest}\"")
    ("\"Fading \\\"echo\\\"\"", true, true)
  expectEq "an operation is named for its function" (at_ d ["paths", "/echo-text", "post", "operationId"]) "\"echo_text\""
  expectEq "its body is the flow's input, under the name of Rust's struct"
    (at_ d ["paths", "/echo-text", "post", "requestBody", "content", "application/json", "schema"]) "{\"$ref\":\"#/components/schemas/SplitTextInput\"}"
  check "and takes plain text, with a query parameter for each other field"
    (at_ d ["paths", "/echo-text", "post", "requestBody", "content", "text/plain", "schema"] == "{\"type\":\"string\"}"
      && has (at_ d ["paths", "/echo-text", "post", "parameters"]) "\"name\":\"delimiter\"")
  check "every schema's name is a type of types.rs, or the refusal's"
    (match (d.getObjVal? "components").toOption.bind (fun c => (c.getObjVal? "schemas").toOption) with
     | some (.obj schemas) => schemas.toList.all (fun (name, _) => name == "Problem" || has (text files "src/types.rs") s!"pub struct {name} " || has (text files "src/types.rs") s!"pub enum {name} ")
     | _ => false)
  expectEq "the description is the same document as Python's, but for the names of its schemas' cases"
    (at_ d ["paths", "/echo-text", "post", "responses", "204"])
    (at_ ((Json.parse (← IO.FS.readFile "examples/emitted/fading-echo/src/fading_echo/openapi.json")).toOption.getD .null) ["paths", "/echo-text", "post", "responses", "204"])
  -- Fields by type
  let typed := text ((← fields "typed" (op "typed" [("content", .str "name")])).toOption.getD []) "src/api.rs"
  for part in ["Query { name: \"str\", required: false, as_json: false },", "Query { name: \"int\", required: false, as_json: true },", "content: Some(\"name\"),"] do
    check s!"the flow of typed fields holds {part}" (has typed part)
  check "a field that fits no query parameter has none" (!has typed "Query { name: \"list\"")
  let opposedFiles := (← fields "opposed" (op "opposed" [("content", .str "no_flag")])).toOption.getD []
  check "a field that must be given is a query parameter that must be"
    (has (text opposedFiles "src/api.rs") "Query { name: \"flag\", required: true, as_json: true },")
  check "the tests are told which query parameters plain text must give"
    (has (text opposedFiles "tests/api.rs") "let operations: [(&str, bool, &[&str]); 1] = [(\"/opposed\", true, &[\"flag\"])];")
  let o := op "fields" [("fails", names ["Refused"]), ("plain", Json.mkObj [("Taken", .str "note")])]
  let json := text ((← fields "fields" o).toOption.getD []) "src/api.rs"
  check "an operation without content takes JSON only" (has json "content: None," && has json "query: &[],")
  check "the failing endings and the plain fields are in the module" (has json "fails: &[\"Refused\"]," && has json "plain: &[(\"Taken\", \"note\")],")
  -- A route's function
  let several := (← echo [api "Several" [op "echo-words", op "echo-text"]]).toOption.getD []
  check "two operations are two routes, in the order of their flows' names"
    (has (text several "src/api.rs") ".route(\"/echo-text\", post(echo_text::<P, S>))\n        .route(\"/echo-words\", post(echo_words::<P, S>))"
      && has (text several "tests/api.rs") "described(&[(\"/echo-text\", \"echo_text\"), (\"/echo-words\", \"echo_words\")]);"
      && has (text several "tests/api.rs") "let operations: [(&str, bool, &[&str]); 2] = [(\"/echo-text\", false, &[]), (\"/echo-words\", false, &[])];")
  let named := (← emit "Tests/data/cli-fields.json" "type" "fields-pkg" [api "Named" [op "type"]] both).toOption.getD []
  check "a flow named for a word Rust keeps has a function Rust can name, and its own path"
    (has (text named "src/api.rs") ".route(\"/type\", post(type_::<P, S>))" && has (text named "src/api.rs") "async fn type_<P, S>(")
  -- What the neutral module refuses is refused here too, by name
  expectError "an API with no api direction" (← emit "examples/fading-echo.json" "echo-text" "fading-echo" [api "Echo" [echoOp]]) ["the API Echo", "no api direction"]
  expectError "a flow the package doesn't hold" (← echo [api "Echo" [op "order-total"]]) ["order-total", "echo-text"]
  expectError "content with a needed field that fits no query parameter" (← fields "fields" (op "fields" [("content", .str "note")]))
    ["content is note", "items", "Leave content out"]
  expectError "content that isn't text" (← fields "fields" (op "fields" [("content", .str "items")])) ["items", "Text"]
  expectError "a quiet node that is no handoff" (← echo [api "Echo" [op "echo-text" [("quiet", names ["echo-words/join"])]]]) ["echo-words/join", "handoff"]
  let renamed := (← flowsOf "Tests/data/cli-fields.json").map (fun f => if f.name == "bare" then { f with name := "openapi.json" } else f)
  let profile := Json.mkObj ([("name", .str "rust-interfaces"), ("language", rs "rust-2021" "language"),
    ("component", Tests.Binding.term "flow-bind:library" "component" "determined")] ++ both)
  let binding := Json.mkObj [("binding", .str "b"), ("flow", .str "openapi.json"), ("package", .str "fields-pkg"), ("profile", profile),
    ("interfaces", .arr #[api "Described" [op "openapi.json"]])]
  let fieldsFile ← readFile "Tests/data/cli-fields.json"
  expectError "a flow that would be served where the description is"
    ((Emit.Binding.read "x" (some binding)).bind (fun b => Emit.package fieldsFile renamed "openapi.json" b "sound"))
    ["the API Described", "openapi.json", "/openapi.json", "description"]
  -- What a router runs with
  let ops := (← emit "examples/emitted/ops.json" "ops" "ops" [api "Ops" [op "ops"]] both).toOption.getD []
  check "a flow that calls a provided interface gives its API no case, and a test without answers"
    ((casesOf ops "tests/fixtures/api/ops.json").isEmpty && has (text ops "tests/api.rs") "fn ops_without_answers() {"
      && has (text ops "tests/api.rs") "each(\"ops/run.json\", &|file, case| {\n        unanswered(\"/ops\", case, &|j| {"
      && has (text ops "tests/api.rs") "Ok(flows::ops::run(&input, &Context::new(&common::Defaults, &::ops::supplied::Bodies)))")
  let corpus := (← emit "examples/corpus-check.json" "corpus-check" "corpus-check" [api "Corpus" [op "corpus-check"]] both).toOption.getD []
  check "a flow that needs a body gives its API no case, and a test without answers"
    (has (text corpus "src/api.rs") "async fn corpus_check<P, S>(" && (casesOf corpus "tests/fixtures/api/corpus-check.json").isEmpty
      && has (text corpus "tests/api.rs") "fn corpus_check_without_answers() {")

end Tests.RsApi
