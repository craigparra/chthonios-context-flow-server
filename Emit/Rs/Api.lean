import Emit.OpenApi
import Emit.Rs.Cli
/-!
A flow as an API: a function that gives an axum `Router`, and the cases its tests are given.

`api.rs` is the only module that knows of content types and statuses, and the only one that names axum or tokio. It
is behind the feature `api`, and nothing of the library names it. A handler takes the request's bytes, decodes them
itself, and reads them with the package's own reader of JSON, so the library alone decides what a value is. A reply
is written by the package's own writer, as `flow run` prints it. The router binds no port: whoever builds it serves
it, and gives it what answers the provided interfaces and the effect and relation nodes.
-/
namespace Emit.Rs

open Flow
open Lean (Json)

/-- The names `api.rs` has at its top, which a route's function can't take. -/
def apiNames : List String :=
  ["Body", "Bytes", "BytesRejection", "RawQuery", "State", "HeaderMap", "HeaderName", "HeaderValue", "StatusCode", "Response", "Router",
   "ACCEPT", "CONTENT_TYPE", "Arc", "Context", "Fault", "Rest", "Wire", "Provided", "Supplied", "flows", "json", "rt", "types", "get", "post",
   "JSON", "TEXT", "OPENAPI", "Query", "Shape", "Given", "Sent", "Run", "replied", "reply", "problem", "told", "not_found", "not_allowed",
   "description", "header", "sent", "wants_text", "unquoted", "parameter", "decoded", "parsed", "input", "finish", "serve", "blocking", "router",
   "Method", "Uri", "elsewhere", "unreserved", "tests"]

/-- Where the router serves the description. -/
def descriptionPath : String := "/openapi.json"

/-- The names Rust gives the flows' types, which the description's schemas take: a struct's and an enum's. A case
has no type of its own in Rust, so its schema is written where it is used. -/
def typeNames (nm : Named) : TypeNames := { records := nm.records, cases := [], unions := nm.unions }

/-- The binding's API, each operation with its route's function in `api.rs`. -/
def checkApi (b : Binding) (flows emitted : List Flow) : Except String (Option Api) := do
  let api ← Emit.checkApi (fun names => distinctBy "_" (names.map functionName) apiNames) b flows emitted
  if let some a := api then
    -- The router serves the description at a path of its own, and axum panics on two routes with one path.
    if let some o := a.ops.find? (·.path == descriptionPath) then
      throw s!"the binding: the API {a.title}: the flow {o.fronted.flow.name} would be served at {descriptionPath}, where the API's description is. Leave it out of the API"
  pure api

private def rsBool (b : Bool) : String := if b then "true" else "false"

private def pairs (xs : List (String × String)) : String :=
  "&[" ++ ", ".intercalate (xs.map (fun (a, b) => s!"({rsString a}, {rsString b})")) ++ "]"

/-- The bounds every function over what a router is given has. -/
def givenBounds : List String :=
  ["where", "    P: Provided + Send + Sync + 'static,", "    S: Supplied + Send + Sync + 'static,", "{"]

/-- One operation's function. `inT` is the Rust type of its flow's input. -/
def routeFunction (mods : List (String × String)) (o : ApiOp) (inT : String) : List String :=
  let f := o.fronted.flow
  let op := o.fronted.operation
  let query := o.query.map (fun (g, t) =>
    "Query { " ++ s!"name: {rsString g}, required: {rsBool t.optOf?.isNone}, as_json: {rsBool (switchKind (unOpt t) != .text)}" ++ " },")
  let fails := "&[" ++ ", ".intercalate ((op.fails.toArray.qsort (· < ·)).toList.map rsString) ++ "]"
  let quiet := pairs ((o.fronted.quiet.toArray.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2))).toList)
  [s!"/// `POST {docText o.path}`: runs the flow {docText f.name}.",
   s!"async fn {o.function}<P, S>(",
   "    State(given): State<Arc<Given<P, S>>>,",
   "    headers: HeaderMap,",
   "    RawQuery(query): RawQuery,",
   "    body: Result<Bytes, BytesRejection>,",
   ") -> Response"] ++ givenBounds ++ [
   "    static SHAPE: Shape = Shape {",
   s!"        content: {(op.content.map (fun c => s!"Some({rsString c})")).getD "None"},"]
  ++ (if query.isEmpty then ["        query: &[],"] else ["        query: &["] ++ indent (indent (indent query)) ++ ["        ],"])
  ++ [s!"        plain: {pairs op.plain},",
   s!"        fails: {fails},",
   s!"        quiet: {quiet},",
   "    };",
   "    let sent = match sent(&headers, query, body) {",
   "        Ok(sent) => sent,",
   "        Err(refused) => return refused,",
   "    };",
   "    blocking(move || {",
   "        let cx = Context::new(&given.provided, &given.supplied);",
   "        serve(&SHAPE, &sent, &|j| {",
   s!"            let input = <{inT} as Wire>::from_json(j)?;",
   s!"            Ok(flows::{ident (flowMod mods f.name)}::run(&input, &cx))",
   "        })",
   "    })",
   "    .await", "}"]

/-- `api.rs`, without its header: a function for each operation, and `router`. -/
def apiModule (b : Binding) (mods : List (String × String)) (a : Api) (inputOf : Flow → String) : String :=
  let head := [s!"//! The API of {docText b.package}, as its binding gives it.", "//!",
    "//! Only this module knows of content types and statuses, and only it names axum and tokio. Each route reads its",
    "//! flow's input from the request's own bytes, runs the flow through the library, and replies with how the run",
    "//! rested. `router` gives the routes and binds no port: whoever calls it serves them. The description the router",
    "//! serves is openapi.json, which the generator wrote from the flows' types.", allowed, "",
    "use crate::provided::Provided;", "use crate::rest::{Context, Fault, Rest};", "use crate::rt::Wire;", "use crate::supplied::Supplied;",
    "use crate::{flows, json, rt, types};",
    "use axum::body::{Body, Bytes};", "use axum::extract::rejection::BytesRejection;", "use axum::extract::{RawQuery, State};",
    "use axum::http::header::{HeaderName, ACCEPT, CONTENT_TYPE};", "use axum::http::{HeaderMap, HeaderValue, Method, StatusCode, Uri};",
    "use axum::response::Response;", "use axum::routing::{get, post};", "use axum::Router;", "use std::sync::Arc;"]
  let routes := a.ops.map (fun o => s!"        .route({rsString o.path}, post({o.function}::<P, S>))")
  let elsewhere := ["/// A path no route has, as it is written. Where it is a route's path with a letter, a digit, `-`, `.`, `_` or `~`",
    "/// escaped, it is that route's path, and the route answers.",
    "async fn elsewhere<P, S>(",
    "    State(given): State<Arc<Given<P, S>>>,",
    "    method: Method,",
    "    uri: Uri,",
    "    headers: HeaderMap,",
    "    RawQuery(query): RawQuery,",
    "    body: Result<Bytes, BytesRejection>,",
    ") -> Response"] ++ givenBounds ++ [
    "    let path = unreserved(uri.path());",
    "    if path == uri.path() {",
    "        return not_found().await;",
    "    }",
    "    match (path.as_str(), method == Method::POST) {",
    s!"        ({rsString descriptionPath}, _) if method == Method::GET || method == Method::HEAD => description().await,",
    s!"        ({rsString descriptionPath}, _) => not_allowed().await,"]
    ++ a.ops.flatMap (fun o => [
      s!"        ({rsString o.path}, true) => {o.function}(State(given), headers, RawQuery(query), body).await,",
      s!"        ({rsString o.path}, false) => not_allowed().await,"])
    ++ ["        _ => not_found().await,", "    }", "}"]
  let router := ["/// The routes of the API: `POST` for each operation, and the description at `GET /openapi.json`. A run is given",
    "/// `provided`, which answers the provided interfaces, and `supplied`, which answers for the effect and relation",
    "/// nodes: the library's `Standard`, where the package has one, and `Bodies`, or the caller's own. Nothing is bound",
    "/// or served here.",
    "pub fn router<P, S>(provided: P, supplied: S) -> Router"] ++ givenBounds ++ [
    "    Router::new()", "        .route(\"/openapi.json\", get(description))"] ++ routes ++ [
    "        .fallback(elsewhere::<P, S>)", "        .method_not_allowed_fallback(not_allowed)",
    "        .with_state(Arc::new(Given { provided, supplied }))", "}"]
  "\n".intercalate head ++ "\n\n" ++ apiSource
    ++ String.join (a.ops.map (fun o => "\n" ++ "\n".intercalate (routeFunction mods o (inputOf o.fronted.flow)) ++ "\n"))
    ++ "\n" ++ "\n".intercalate elsewhere ++ "\n\n" ++ "\n".intercalate router ++ "\n"

/-- The API's layer: axum, with no feature of its own, and tokio, for work that blocks. Its tests add tower and
http-body-util. -/
def apiLayer : Layer :=
  let pinned := fun (c more : String) => (c, s!"{c} = " ++ "{ " ++ s!"version = \"={(crates.lookup c).getD "0.0.0"}\", {more}" ++ " }")
  { feature := "api",
    crates := [pinned "axum" "optional = true, default-features = false", pinned "tokio" "optional = true, features = [\"rt\"]"],
    dev := [("http-body-util", s!"http-body-util = \"={(crates.lookup "http-body-util").getD "0.0.0"}\""),
            pinned "tower" "features = [\"util\"]"] }

/-- `tests/api.rs`, without its header: the router, held to its cases. The test compares, and decides nothing. An
operation whose flow needs a body or a supplied interface has no case, so each run fixture's input is sent to it
instead, and the reply must be one the API gives: a 501 that names the node where a body isn't written. -/
def apiTestModule (lib : String) (b : Binding) (flows : List Flow) (mods : List (String × String)) (inputOf : Flow → String) (a : Api) : String :=
  let names := distinctBy "_" (a.ops.map (·.function))
  let without := (a.ops.zip names).filter (fun (o, _) => let needs := flowNeeds flows o.fronted.flow; needs.supplied || needs.provided)
  let operationRow := fun (o : ApiOp) =>
    let needed := (o.query.filter (fun (_, t) => t.optOf?.isNone)).map (fun (g, _) => rsString g)
    s!"({rsString o.path}, {rsBool o.fronted.operation.content.isSome}, &[{", ".intercalate needed}])"
  let tests := [fileTest "cases" "The API, held to the cases Lean derived from its flows' run fixtures: what is sent, the status, and the body."
      s!"api/{b.package}.json" ["check(case)"],
    ["/// Each path the description has is a route that takes `POST`, with its operation's name, and the description",
     "/// served is the one generated.", "#[test]", "fn description() {",
     s!"    described(&[{", ".intercalate (a.ops.map (fun o => s!"({rsString o.path}, {rsString o.function})"))}]);", "}"],
    ["/// What every operation refuses, each with its status and a body that says why, never with a panic.", "#[test]",
     "fn refusals() {", s!"    let operations: [(&str, bool, &[&str]); {a.ops.length}] = [{", ".intercalate (a.ops.map operationRow)}];",
     "    refused(&operations);", "}"],
    ["/// The API refuses what Lean lists for it, each with its status.", "#[test]", "fn listed_refusals() {",
     s!"    listed({rsString s!"api/{b.package}.json"});", "}"]]
    ++ without.map (fun (o, name) =>
      [s!"/// {docText o.fronted.flow.name} needs what the tests' router hasn't, so Lean has no case for it. Sent each input Lean ran, the",
       "/// API replies as the library does on the same input: with exactly 501 and the node's name where a body isn't written.", "#[test]",
       s!"fn {name}_without_answers() " ++ "{",
       s!"    each({rsString s!"{o.fronted.flow.name}/run.json"}, &|file, case| " ++ "{",
       s!"        unanswered({rsString o.path}, case, &|j| " ++ "{",
       s!"            let input = <{inputOf o.fronted.flow} as Wire>::from_json(j)?;",
       s!"            Ok(flows::{ident (flowMod mods o.fronted.flow.name)}::run(&input, &Context::new(&common::Defaults, &::{lib}::supplied::Bodies)))",
       "        })", "    });", "}"])
  let head := ["//! The API, called in the test's own process: no port is bound. Each request is given to the router as a",
    "//! tower service, on a tokio runtime of the test's own thread.", "#![cfg(feature = \"api\")]", testAllowed, "", "mod common;", "",
    "use axum::body::Body;", "use axum::http::{Request, StatusCode};", "use common::{each, part, same};", "use http_body_util::BodyExt;",
    "use tower::ServiceExt;", s!"use ::{lib}::rest::" ++ "{Context, Fault, Rest};", s!"use ::{lib}::rt::Wire;",
    s!"use ::{lib}::" ++ "{api, flows, json, rt, types};", "",
    "/// The router the tests call: the package's own answer for each provided interface that has one, and the body files.",
    "fn router() -> axum::Router {", s!"    api::router(common::Defaults, ::{lib}::supplied::Bodies)", "}"]
  "\n".intercalate head ++ "\n\n" ++ apiTestSource ++ "\n" ++ "\n\n".intercalate (tests.map (fun t => "\n".intercalate t)) ++ "\n"

end Emit.Rs
