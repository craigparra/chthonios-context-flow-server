import Emit.OpenApi
import Emit.Js.Cli
/-!
A flow as an API: an Express application or a Hono application, the description it serves, and the cases its tests
are given.

`src/api-express.js` or `src/api-hono.js` is the only module that knows of content types and statuses, and the only
one that imports anything that has to be installed. It reads each body as the bytes that were sent and gives their
text to the runtime's own reader, so that the library alone decides what a value is, and a reply is written by the
codec, as `flow run` prints it. What reads a request and writes a reply is one fixed text, `runtime/api.js`, which
knows neither framework: each framework adds only how it hands a request over and takes a reply back.

The Hono module imports nothing from Node and uses only the web's own requests and responses, so it runs wherever
Hono does. The Express module reads the description from its file, and the Hono module holds the description's text.
-/
namespace Emit.Js
open Flow
open Lean (Json)

/-- The names an API's module has at its top, in either framework. A route's table takes none of them. -/
def apiNames : List String :=
  ["readFileSync", "express", "Hono", "codec", "JSON_TYPE", "TEXT_TYPE", "ENCODER", "DESCRIPTION", "Turned", "reply", "problem", "notFound",
   "notAllowed", "broken", "described", "kindOf", "wantsText", "decoded", "bounded", "loaded", "queried", "inputOf", "finish", "serve", "queryOf",
   "bytesOf", "send", "respond", "route", "createApp", "app"]

/-- The binding's API, each operation with the name of its table in the module, which the description gives as its
`operationId`. -/
def checkApi (b : Binding) (flows emitted : List Flow) : Except String (Option Api) :=
  Emit.checkApi (fun names => distinct (names.map (fun n => safe (lowerCamel n))) (apiNames ++ jsKeywords ++ globalNames)) b flows emitted

/-- The framework a term directs, as the module's file is named for it. -/
def apiFramework (term : String) : Option String :=
  if term == "flow-bind-js:express" then some "express" else if term == "flow-bind-js:hono" then some "hono" else none

def apiStem (emitted : List Flow) (framework : String) : String := layerStem emitted s!"api-{framework}"

/-- Whether a flow's name is a route as it is written: letters, digits, `-`, `_`, `.` and `~`, which no framework
reads as a pattern and no address writes another way. -/
def plainRoute (name : String) : Bool :=
  !name.isEmpty && name.toList.all (fun c => (c.isAlphanum && c.toNat < 128) || c == '-' || c == '_' || c == '.' || c == '~')

/-- Holds each path to what a route can be. The neutral module makes a path of a flow's name as it is. -/
def checkRoutes (a : Api) : Except String Unit := do
  for o in a.ops do
    if !plainRoute o.fronted.flow.name then
      throw (s!"the binding: the API {a.title}: the flow {o.fronted.flow.name} has a name that is no route as it is written. "
        ++ "A route's name holds letters, digits, -, _, . and ~: rename the flow")
    if o.path == "/openapi.json" then
      throw s!"the binding: the API {a.title}: the flow {o.fronted.flow.name} would have the route of the API's own description. Rename the flow"

instance : Coe Named TypeNames := ⟨fun nm => ⟨nm.records, nm.cases, nm.unions.filterMap (fun (t, name) =>
  match t with
  | .union cs => some (cs, name)
  | _ => none)⟩⟩

/-- One operation's table: what the fixed text needs to serve it. -/
def apiTable (emitted : List Flow) (o : ApiOp) : List String :=
  let op := o.fronted.operation
  let query := o.query.map (fun (g, t) => s!"[{jsString g}, {jsBool t.optOf?.isNone}, {jsBool (switchKind (unOpt t) != .text)}]")
  [s!"/** The operation that runs {commentText o.fronted.flow.name}. A query parameter is its name, whether it is needed, and whether it is JSON. */",
   s!"const {o.function} = " ++ "{",
   s!"  flow: {jsString o.fronted.flow.name},",
   s!"  start: {jsString o.fronted.start.name},",
   s!"  run: {layerFlow emitted o.fronted.flow}.run,",
   s!"  content: {(op.content.map jsString).getD "null"},",
   s!"  query: [{", ".intercalate query}],",
   s!"  plain: new Map([{", ".intercalate (op.plain.map (fun (k, v) => s!"[{jsString k}, {jsString v}]"))}]),",
   s!"  fails: {jsSet op.fails},",
   s!"  quiet: {jsSet (o.fronted.quiet.map quietKey)},",
   "};"]

def apiFlowImports (emitted : List Flow) (a : Api) : List String :=
  (emitted.filter (fun f => a.ops.any (·.fronted.flow.name == f.name))).map (fun f =>
    s!"import * as {layerFlow emitted f} from \"./{flowStem emitted f}.js\";")

/-- `src/api-express.js`, without its header. -/
def expressModule (b : Binding) (emitted : List Flow) (a : Api) : String :=
  let head := [s!"// The API of {commentText b.package}, as its binding gives it: an Express application. Only this module knows of content types and",
    "// statuses, and only it needs Express installed. Each route reads its flow's input from the bytes that were sent,",
    "// runs the flow through the library, and replies with how the run rested. The description the application serves",
    "// is openapi.json, which the generator wrote from the flow's types.",
    "import { readFileSync } from \"node:fs\";", "", "import express from \"express\";", "",
    "import * as codec from \"./codec.js\";", "import * as $ from \"./runtime.js\";"] ++ apiFlowImports emitted a
  let routes := a.ops.flatMap (fun o =>
    [s!"  app.post({jsString o.path}, route({o.function}));",
     s!"  app.all({jsString o.path}, (req, res) => send(res, notAllowed(\"POST\")));"])
  let application := ["/** The description the generator wrote. The application serves it, and derives none of its own. */",
    "const DESCRIPTION = readFileSync(new URL(\"./openapi.json\", import.meta.url));", "",
    "/**",
    s!" * The API {commentText a.title}, as an Express application: to listen with, or to mount in another.",
    " *",
    " * It reads each body itself, as bytes. Mounted after express.raw, it takes the bytes that left, and so a deployment",
    " * sets a limit on a body's size. Mounted after any other body parser, it can't know what was sent, and says 500.",
    " * @returns {import(\"express\").Express}",
    " */",
    "export function createApp() {",
    "  const app = express();",
    "  app.disable(\"x-powered-by\");",
    "  // A path is its route as it is written: /a/ and /A are not /a.",
    "  app.enable(\"strict routing\");",
    "  app.enable(\"case sensitive routing\");",
    "  app.get(\"/openapi.json\", (req, res) => send(res, described(DESCRIPTION)));",
    "  app.all(\"/openapi.json\", (req, res) => send(res, notAllowed(\"GET, HEAD\")));"]
    ++ routes ++
    ["  app.use((req, res) => send(res, notFound()));",
     "  // A path that no address can be is not found. Whatever else breaks is said in a word, and never as the fault.",
     "  // eslint-disable-next-line no-unused-vars",
     "  app.use((fault, req, res, next) => {",
     "    if (res.headersSent) {",
     "      res.destroy();",
     "      return;",
     "    }",
     "    send(res, fault instanceof URIError ? notFound() : broken());",
     "  });",
     "  return app;",
     "}"]
  "\n".intercalate head ++ "\n" ++ apiHelpers ++ apiExpressHelpers
    ++ String.join (a.ops.map (fun o => "\n" ++ "\n".intercalate (apiTable emitted o) ++ "\n"))
    ++ "\n" ++ "\n".intercalate application ++ "\n"

/-- `src/api-hono.js`, without its header. -/
def honoModule (b : Binding) (emitted : List Flow) (a : Api) (document : String) : String :=
  let head := [s!"// The API of {commentText b.package}, as its binding gives it: a Hono application. Only this module knows of content types and",
    "// statuses, and only it needs Hono installed. It imports nothing from Node and uses only the web's own requests",
    "// and responses, so it runs wherever Hono does. Each route reads its flow's input from the bytes that were sent,",
    "// runs the flow through the library, and replies with how the run rested. The description the application serves",
    "// is the text of openapi.json, which the generator wrote from the flow's types.",
    "import { Hono } from \"hono\";", "",
    "import * as codec from \"./codec.js\";", "import * as $ from \"./runtime.js\";"] ++ apiFlowImports emitted a
  let lines := ((document.splitOn "\n").filter (· != "")).map (fun l => "  " ++ jsString l ++ ",")
  let routes := a.ops.flatMap (fun o =>
    [s!"app.post({jsString o.path}, route({o.function}));",
     s!"app.all({jsString o.path}, () => respond(notAllowed(\"POST\")));"])
  let application := ["/** The description the generator wrote, as openapi.json holds it. The application serves it, and derives none of its own. */",
    "const DESCRIPTION = ENCODER.encode(["] ++ lines ++ ["].join(\"\\n\") + \"\\n\");", "",
    "/**",
    s!" * The API {commentText a.title}, as a Hono application: to serve by its fetch, or to mount in another with route.",
    " * A path is its route as it is written: /a/ is not /a.",
    " */",
    "export const app = new Hono({ strict: true });", "",
    "app.get(\"/openapi.json\", () => respond(described(DESCRIPTION)));",
    "app.all(\"/openapi.json\", () => respond(notAllowed(\"GET, HEAD\")));"]
    ++ routes ++
    ["app.notFound(() => respond(notFound()));",
     "// Whatever breaks is said in a word, and never as the fault.",
     "app.onError(() => respond(broken()));", "",
     "export default app;"]
  "\n".intercalate head ++ "\n" ++ apiHelpers ++ apiHonoHelpers
    ++ String.join (a.ops.map (fun o => "\n" ++ "\n".intercalate (apiTable emitted o) ++ "\n"))
    ++ "\n" ++ "\n".intercalate application ++ "\n"

/-- The API's module, for the framework the profile directs. -/
def apiModule (framework : String) (b : Binding) (emitted : List Flow) (a : Api) (document : String) : String :=
  if framework == "hono" then honoModule b emitted a document else expressModule b emitted a

/-- What `package.json` gains for an API: what has to be installed, each pinned exactly, as its direction says. -/
def apiProject (framework : String) : List (String × Json) :=
  if framework == "hono" then
    [("dependencies", Json.mkObj [("hono", .str "5.0.6")]), ("devDependencies", Json.mkObj [("@hono/node-server", .str "2.2.0")])]
  else [("dependencies", Json.mkObj [("express", .str "5.3.0")])]

/-- The Node a package needs: Hono's own floor where it has Hono, and the library's otherwise. -/
def nodeFloor (framework : Option String) : String := if framework == some "hono" then ">=22.12" else ">=22"

/-- `test/api.test.js`, without its header: the application, held to its cases. The test compares, and decides nothing. -/
def apiTestModule (framework : String) (b : Binding) (emitted : List Flow) (a : Api) : String :=
  let common := ["import assert from \"node:assert/strict\";"]
  let first := s!"const PATH = {jsString ((a.ops.head?.map (·.path)).getD "/")};"
  let head := if framework == "hono" then
      ["// The API, held to the cases Lean derived from its flows' run fixtures, and to the requests it must refuse. The",
       "// application is called in this process, and once through a server on Node."] ++ common
      ++ ["import { readFileSync } from \"node:fs\";", "import test from \"node:test\";", "",
          "import { serve } from \"@hono/node-server\";", "",
          s!"import * as whole from \"../src/{apiStem emitted framework}.js\";", "import * as $ from \"../src/runtime.js\";", "",
          "const { app } = whole;", first]
    else
      ["// The API, held to the cases Lean derived from its flows' run fixtures, and to the requests it must refuse. The",
       "// application is served on a port of the machine's choosing, and called by fetch."] ++ common
      ++ ["import { once } from \"node:events\";", "import { readFileSync } from \"node:fs\";", "import test, { after, before } from \"node:test\";", "",
          "import express from \"express\";", "",
          s!"import " ++ "{ createApp }" ++ s!" from \"../src/{apiStem emitted framework}.js\";", "import * as $ from \"../src/runtime.js\";", "", first]
  "\n".intercalate head ++ "\n" ++ (if framework == "hono" then apiHonoTestHelpers else apiExpressTestHelpers) ++ apiTestHelpers
    ++ s!"\napi({jsString b.package});\n"

end Emit.Js
