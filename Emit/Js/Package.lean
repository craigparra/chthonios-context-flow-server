import Emit.Js.Run
import Emit.Js.Cli
import Emit.Js.Api
import Emit.Js.Provided
import Emit.Js.Runtime
import Emit.Js.Vocabulary
import Emit.Binding
import Emit.Examples
import Emit.Fixtures
import Emit.File
/-!
A flow as a JavaScript package: `package.json`, the modules under `src/`, and under `test/` the fixtures Lean computed
and the tests that hold the modules to them.
-/
namespace Emit.Js
open Flow
open Lean (Json)

/-- The acorn that reads a body to break it, pinned exactly. It has no dependency of its own. -/
def acornVersion : String := "8.19.2"

/-- `scripts/examples.js`, without its header. `bodies` is each judged node's flow, name, body module and
function, and its flow's module. -/
def examplesScript (bodies : List (String × String × String × String × String)) : String :=
  examplesText.replace "__BODIES__" ("\n".intercalate (bodies.map (fun (flow, node, module, function, flowModule) =>
    s!"  [{jsString flow}, {jsString node}, {jsString module}, {jsString function}, {jsString flowModule}],")))

/-- `scripts/mutation.js`, without its header, which breaks only the files of `bodies`, each after its node
as `<flow>/<node>`. -/
def mutationScript (bodies : List (String × String)) : String :=
  mutationText.replace "__BODIES__" ("\n".intercalate (bodies.map (fun (key, p) => s!"  [{jsString key}, {jsString p}],")))

/-- Whether two values of the type can have one JSON. An optional `Json` can: a `Json` that is `null` and no `Json`
at all are both written `null`, in Lean as here, and read back as none. A test of such a type compares what is
written, not what is read. -/
partial def jsonLoses : Ty → Bool
  | .list t | .set t => jsonLoses t
  | .map k v => jsonLoses k || jsonLoses v
  | .record fs => fs.toList.any (fun (_, t) => jsonLoses t)
  | .union cs => Ty.optOf? (.union cs) == some .opaque || cs.toList.any (fun (_, t) => jsonLoses t)
  | _ => false

/-- Whether a path is of a file made once and then left alone: a body, which is the reader's to write. -/
def isBody (path : String) : Bool :=
  match path.splitOn "/" with
  | ["src", "bodies", _, file] => file.endsWith ".js"
  | _ => false

/-- A node's body file: made once, with a function that has no answer yet. -/
def bodyFile (b : Binding) (emitted : List Flow) (top : String) (f : Flow) (n : Node) : M File := do
  let kind := if n.kind == .relation then "relation" else "effect"
  let cases ← n.outW.toList.mapM (fun (c, ct) => do
    pure s!"new T.{← caseClass c ct}({if ct == Ty.unit then "" else "value"})")
  let told := match b.bodyDirections top f.name n.name with
    | [] => []
    | told => [" *", s!" * Directions, from the binding {commentText b.name}:"] ++ told.map (fun t => s!" * - {t.term}: {commentText t.comment}")
  let inT ← jsType "$." "T." n.inTy
  let outT ← jsType "$." "T." (.union n.outW)
  let lines := [s!"// Made once by flow emit, and never written again. This file is yours: write the body of {commentText n.name} here.",
    "import * as $ from \"../../runtime.js\";", "import * as T from \"../../types.js\";", "",
    "/**", s!" * The {kind} node {commentText n.name} of {commentText f.name}. Give one of {", ".intercalate cases},",
    " * or null when there is no answer. The function may be async. Until it is written it throws $.NoBody, so that",
    " * a body nobody has written is never taken for a body with no answer."] ++ told ++ [
    " *", " * @param {" ++ inT ++ "} input", " * @returns {" ++ outT ++ " | null | Promise<" ++ outT ++ " | null>}", " */",
    s!"export function {nodeFn f n}(input) " ++ "{", s!"  throw new $.NoBody({jsString n.name}, {jsString f.name});", "}"]
  pure { path := bodyPath emitted f n, content := "\n".intercalate lines ++ "\n", once := true }

/-- A name a package exports, checked: the flows it stands for, each with the class of its input. -/
structure Exported where
  name : String
  flows : List (Flow × String)

/-- The binding's exports, or why one can't be. `taken` are the names the package has already, and `inputs` gives
each flow's input type with the name of its class. -/
def checkExports (b : Binding) (emitted : List Flow) (inputs : List (String × Ty × String)) (taken : List String) :
    Except String (List Exported) := do
  let mut out : List Exported := []
  for e in b.exports do
    let n := e.name
    if n.isEmpty || !n.toList.all (fun c => c.isAlphanum || c == '_' || c == '$') || (n.toList.head?.map Char.isDigit).getD true then
      throw s!"the binding: {n} can't be a name the package exports. Use letters, digits, _ and $, not starting with a digit"
    if jsKeywords.contains n || globalNames.contains n then
      throw s!"the binding: {n} is a word JavaScript keeps for itself, so the package can't export it"
    if n == "run" then throw "the binding: run is what each flow's module calls its own entry. Export the flow under another name"
    if n == "then" then
      throw "the binding: a module that exports then is taken for a promise, and await import of the package would wait on it for ever. Export the flow under another name"
    if taken.contains n then throw s!"the binding: the package has {n} already. Export the flow under another name"
    if out.any (·.name == n) then throw s!"the binding: {n} is exported twice"
    let mut flows : List (Flow × String) := []
    for name in e.flows do
      let f ← match emitted.find? (·.name == name.toLower) with
        | some f => pure f
        | none => throw s!"the binding: {n} stands for the flow {name.toLower}, which the package doesn't hold. It holds {", ".intercalate (emitted.map (·.name))}"
      if flows.any (·.1.name == f.name) then throw s!"the binding: {n} stands for the flow {f.name} twice"
      let (ty, cls) := ((inputs.find? (·.1 == f.name)).map (·.2)).getD (.bool, "")
      if e.flows.length > 1 then
        match ty with
        | .record _ => pure ()
        | _ => throw s!"the binding: {n} stands for several flows, and the input of {f.name} is no record, so no value says which flow it is for"
        if let some (g, _) := flows.find? (·.2 == cls) then
          throw s!"the binding: {n} stands for {g.name} and {f.name}, which both take {cls}, so no value says which flow it is for"
      flows := flows ++ [(f, cls)]
    out := out ++ [{ name := n, flows }]
  -- In the order of their names, so that the order they were written in changes no byte.
  pure (out.toArray.qsort (fun x y => x.name < y.name)).toList

def listed (parts : List String) (last : String) : String :=
  match parts.reverse with
  | [] => ""
  | [one] => one
  | final :: rest => ", ".intercalate rest.reverse ++ s!" {last} " ++ final

/-- `src/index.js`, without its header: everything the package gives, and the names its binding exports. -/
def indexModule (b : Binding) (emitted : List Flow) (top : Flow) (hasProvided : Bool) (exports : List Exported) : String :=
  let several := exports.filter (·.flows.length > 1)
  let singles := (exports.filter (·.flows.length == 1)).flatMap (fun e =>
    e.flows.map (fun (f, _) => "export { run as " ++ e.name ++ " } from \"./" ++ flowStem emitted f ++ ".js\";"))
  let modules := emitted.filter (fun f => several.any (fun e => e.flows.any (·.1.name == f.name)))
  let fns := several.map (fun e =>
    [s!"/** Runs {listed (e.flows.map (fun (f, cls) => s!"{commentText f.name} when given a {cls}")) "and"}, until the run rests.",
     " * Whatever else it is given goes to that flow's `run`.",
     " * @param {" ++ " | ".intercalate (e.flows.map (fun (_, cls) => s!"T.{cls}")) ++ "} input",
     " * @param {{ supplied?: object, provided?: object }} [given]",
     " * @returns {Promise<import(\"./runtime.js\").Rest>}", " */",
     s!"export function {e.name}(input, given) " ++ "{"]
      ++ e.flows.map (fun (f, cls) => s!"  if (input instanceof T.{cls}) return {flowJs emitted f}_.run(input, given);")
      ++ [s!"  throw new TypeError({jsString s!"{e.name} takes {listed (e.flows.map (·.2)) "or"}"});", "}"])
  "\n".intercalate ([s!"// {commentText b.package}: the flow {commentText top.name} as a JavaScript library."]
    ++ modules.map (fun f => s!"import * as {flowJs emitted f}_ from \"./{flowStem emitted f}.js\";")
    ++ (if several.isEmpty then [] else ["import * as T from \"./types.js\";"])
    ++ ["",
    "export {", "  ContractBroken, Decimal, Duration, Ended, HandedOff, Instant, Json, NoAnswer, NoBody, NoEdge, PlainDate, PlainTime, Refused,",
    "  Some, Unanswered, UnansweredCall, Waiting,", "} from \"./runtime.js\";",
    "export * from \"./types.js\";", "export * as codec from \"./codec.js\";", "export * as runtime from \"./runtime.js\";"]
    ++ (if hasProvided then ["export { standard } from \"./provided.js\";"] else [])
    ++ emitted.map (fun f => s!"export * as {flowJs emitted f} from \"./{flowStem emitted f}.js\";")
    ++ singles ++ fns.flatMap (fun fn => [""] ++ fn)) ++ "\n"

/-- `test/flow-<flow>.test.js`: a test for each fixture of the flow, by name. -/
def testModule (emitted : List Flow) (f : Flow) : String :=
  let nodes := f.nodes.filterMap (fun n =>
    if n.kind == .function then some s!"functionNode(subject, {jsString n.name}, {if jsonLoses (.union n.outW) then "true" else "false"});"
    else if isSupplied n then some s!"suppliedNode(subject, {jsString n.name});"
    else none)
  let uses := sortedNames ((if f.nodes.any (·.kind == .function) then ["functionNode"] else [])
    ++ (if f.nodes.any isSupplied then ["suppliedNode"] else []) ++ ["runs"])
  "\n".intercalate ([s!"// {commentText f.name}, held to the fixtures Lean's evaluator computed: each node, then whole runs.",
    s!"import * as subject from \"../src/{flowStem emitted f}.js\";",
    "import { " ++ ", ".intercalate uses ++ " } from \"./harness.js\";", ""] ++ nodes ++ ["runs(subject);"]) ++ "\n"

/-- Every file of the package for `flowName`, in order of path, with the manifest. `verdict` is what the check found:
`sound` or `open`. -/
def package (file : Json) (flows : List Flow) (flowName : String) (b : Binding) (verdict : String) :
    Except String (List File) := do
  let top ← match findFlow flows flowName.toLower with
    | some f => pure f
    | none => throw s!"no flow {flowName}"
  -- The reader takes only this vocabulary's directions. A profile made another way is held to them here.
  if let some t := b.profile.command then
    if t.term != "flow-bind-js:parse-args" then
      throw s!"the binding: flow emit builds no JavaScript command line as {t.term} directs. A package is a library, and its command is by flow-bind-js:parse-args"
  if let some t := b.profile.api then
    if (apiFramework t.term).isNone then
      throw s!"the binding: flow emit builds no JavaScript API as {t.term} directs. A package is a library, and its API is by flow-bind-js:express or flow-bind-js:hono"
  let digest := digestOf file
  let emitted := flowsFor flows top
  let ds ← calledProvided emitted
  let hasProvided := !ds.isEmpty
  let written := emitted.flatMap (fun f => (f.nodes.filter isSupplied).map (fun n => (f, n)))
  let ((modules, bodies, inputs, codec, providedText), nm) ← (do
      nameAll emitted
      nameProvided ds
      let modules ← emitted.mapM (fun f => do pure (f, ← flowModule flows emitted hasProvided f))
      let bodies ← written.mapM (fun (f, n) => bodyFile b emitted top.name f n)
      -- The class of each flow's input, for a name that stands for several flows.
      let inputs ← emitted.mapM (fun f => do
        match f.node? f.start with
        | some n => match n.inTy with
          | .record fs => do pure (f.name, n.inTy, ← classOf (inputHint n) fs)
          | t => pure (f.name, t, "")
        | none => pure (f.name, Ty.bool, ""))
      let providedText ← if ds.isEmpty then pure "" else providedModule b ds
      let codec ← codecModule emitted ds
      pure (modules, bodies, inputs, codec, providedText) : M _).run {}
  let js := fun (text : String) => headerLine digest ++ "\n" ++ text
  let taken := ["ContractBroken", "Decimal", "Duration", "Ended", "HandedOff", "Instant", "Json", "NoAnswer", "NoBody", "NoEdge", "PlainDate",
    "PlainTime", "Refused", "Some", "Unanswered", "UnansweredCall", "Waiting", "codec", "runtime", "standard", "T"]
    ++ nm.typeNames ++ emitted.map (flowJs emitted) ++ emitted.map (fun f => flowJs emitted f ++ "_")
  let exports ← checkExports b emitted inputs taken
  let packageVersion := s!"0.0.0+{(digest.take 12).toString}"
  -- The interfaces: a layer over the library, which changes no file of it but package.json.
  let commands ← checkCommands b flows emitted
  let api ← checkApi b flows emitted
  -- The framework is the profile's, and counts only where the binding has an API.
  let framework := api.bind (fun _ => b.profile.api.bind (fun t => apiFramework t.term))
  if let some a := api then
    checkRoutes a
    if framework.isNone then throw "the binding: it has an API, and its profile has no api direction that says how one is built"
  -- npm installs no package under the name of the package that needs it.
  if let some fw := framework then
    if (apiProject fw).any (fun (_, needed) => (needed.getObjVal? b.package).toOption.isSome) then
      throw (s!"the binding: the package {b.package} has the name of a package its API needs installed, and npm installs no package "
        ++ "into one of its own name. Rename the package")
  let layers := (if commands.isEmpty then [] else [("./cli", Json.str s!"./src/{cliStem emitted}.js")])
    ++ (match framework with
        | some fw => [("./api", Json.str s!"./src/{apiStem emitted fw}.js"), ("./openapi.json", Json.str "./src/openapi.json")]
        | none => [])
  -- What a judge runs: each judged node's body on its examples, and with a mutation direction, on each break of it.
  let judgedBodies := (← judgedNodes emitted top b).map (fun (f, n, _, _) => (f, n))
  let breaks := !judgedBodies.isEmpty && (b.profile.mutation.bind (fun m => b.vocabulary.testing.mutation.lookup m.term)).isSome
  let project := cliProject commands ++ ((framework.map apiProject).getD [])
  -- What reads a body to break it is installed for development alone, beside what an API's tests need.
  let development := (match project.lookup "devDependencies" with | some (.obj kvs) => kvs.toList | _ => [])
    ++ (if breaks then [("acorn", Json.str acornVersion)] else [])
  let scripts := [("test", Json.str "node --test")] ++ (if judgedBodies.isEmpty then [] else [("examples", Json.str "node scripts/examples.js")])
    ++ (if breaks then [("mutation", Json.str "node scripts/mutation.js")] else [])
  let packageJson := Json.mkObj ([
    ("name", .str b.package), ("version", .str packageVersion),
    ("description", .str s!"The flow {top.name}, generated by flow emit {version}."),
    ("type", .str "module"), ("exports", Json.mkObj ([(".", .str "./src/index.js")] ++ layers)),
    ("engines", Json.mkObj [("node", .str (nodeFloor framework))]), ("scripts", Json.mkObj scripts),
    ("generated", generatedJson digest)] ++ project.filter (·.1 != "devDependencies")
    ++ (if development.isEmpty then [] else [("devDependencies", Json.mkObj development)]))
  let mut files : List File := [
    { path := "package.json", content := packageJson.pretty ++ "\n" },
    { path := "src/index.js", content := js (indexModule b emitted top hasProvided exports) },
    { path := "src/runtime.js", content := js runtimeModule },
    { path := "src/types.js", content := js nm.typesModule },
    { path := "src/codec.js", content := js codec },
    { path := "test/harness.js", content := js harnessModule },
    { path := "test/runtime.test.js", content := js runtimeTestModule }] ++ bodies
    ++ (if ds.isEmpty then [] else [{ path := "src/provided.js", content := js providedText }])
  let mut missing : List Missing := []
  let mut cut : List String := []
  let mut allRuns : List (String × Json) := []
  for (f, text) in modules do
    files := files ++ [{ path := s!"src/{flowStem emitted f}.js", content := js text }]
    for n in f.nodes do
      if n.kind == .function || isSupplied n then
        let fx := if isSupplied n then suppliedFixtures f n else nodeFixtures f n
        let path := s!"test/fixtures/{f.name}/nodes/{n.name}.json"
        files := files ++ [{ path, content := jsonFile digest fx.json }]
        missing := missing ++ fx.missing
        if fx.cut then cut := cut ++ [path]
    let (runs, isCut, ms) := runFixtures flows f
    let path := s!"test/fixtures/{f.name}/run.json"
    files := files ++ [{ path, content := jsonFile digest runs }]
    allRuns := allRuns ++ [(f.name, runs)]
    missing := missing ++ ms
    if isCut then cut := cut ++ [path]
    files := files ++ [{ path := s!"test/flow-{flowStem emitted f}.test.js", content := js (testModule emitted f) }]
  files := files ++ [{ path := "test/fixtures/reads.json", content := jsonFile digest (readFixtures emitted) },
    { path := "test/reads.test.js", content := js ("// Each node's input as a caller might send it, read and refused as Lean reads and refuses it.\n"
        ++ "import { reads } from \"./harness.js\";\n\nreads();\n") }]
  if !nm.scalars.isEmpty then
    files := files ++ [{ path := "test/fixtures/scalars.json", content := jsonFile digest (scalarFixtures nm.scalars) },
      { path := "test/scalars.test.js", content := js ("// Each scalar type's JSON, read and refused as Lean reads and refuses it.\n"
        ++ "import { scalars } from \"./harness.js\";\n\nscalars();\n") }]
  if !written.isEmpty then
    let used := (emitted.filter (fun f => f.nodes.any isSupplied))
    files := files ++ [{ path := "test/bodies.test.js", content := js ("\n".intercalate (
      ["// Each body, held to its node's types and its ensures on the node's fixture inputs. One that isn't written yet is", "// skipped, and one that has no answer passes."]
      ++ used.map (fun f => s!"import * as {flowJs emitted f}_ from \"../src/{flowStem emitted f}.js\";")
      ++ ["import { body } from \"./harness.js\";", ""]
      ++ written.map (fun (f, n) => s!"body({flowJs emitted f}_, {jsString n.name}, {if jsonLoses (.union n.outW) then "true" else "false"});")) ++ "\n") }]
  -- The package's own answers are tested apart from the flows: no fixture of theirs ever calls one.
  if !ds.isEmpty then
    files := files ++ ds.map (fun d => { path := s!"test/fixtures/provided/{d.name}.json", content := jsonFile digest (providedFixtures (defaultOf b d.name).isSome d) })
      ++ [{ path := "test/provided.test.js", content := js ("\n".intercalate (
        ["// Each provided interface, apart from the flows: an answer of the package's own is held to the interface's type and", "// contract, and an interface with none has no answer.",
         "import * as subject from \"../src/provided.js\";", "import { providedInterface } from \"./harness.js\";", ""]
        ++ ds.map (fun d => s!"providedInterface(subject, {jsString d.name}, {if (defaultOf b d.name).isSome then "true" else "false"}, {if (b.answers d.name).term == "flow-bind-js:later-instant" then "true" else "false"});")) ++ "\n") }]
  if !exports.isEmpty then
    let pairs := exports.flatMap (fun e => e.flows.map (fun (f, _) => (e, f)))
    files := files ++ [{ path := "test/exports.test.js", content := js ("\n".intercalate (
      ["// Each name the binding exports, held to the run fixtures of each flow it stands for.", "import * as subject from \"../src/index.js\";",
       "import { runs } from \"./harness.js\";", ""]
      ++ pairs.map (fun (e, f) => s!"runs(subject.{flowJs emitted f}, subject.{e.name}, {jsString s!"{e.name}, given an input of {f.name}"});")) ++ "\n") }]
  if !commands.isEmpty then
    files := files ++ [{ path := s!"src/{cliStem emitted}.js", content := js (cliModule b emitted commands) },
      { path := "test/cli.test.js", content := js (cliTestModule emitted commands) }]
      ++ commands.map (fun c => { path := s!"bin/{c.name}.js", content := cliLauncher emitted c digest })
      ++ commands.map (fun c => { path := s!"test/fixtures/cli/{c.name}.json",
                                  content := jsonFile digest (cliFixtures flows c ((allRuns.lookup c.flow.name).getD .null)) })
  if let (some a, some fw) := (api, framework) then
    let document := ((openApi nm flows a packageVersion).setObjVal! "x-generated" (generatedJson digest)).pretty ++ "\n"
    files := files ++ [{ path := s!"src/{apiStem emitted fw}.js", content := js (apiModule fw b emitted a document) },
      { path := "src/openapi.json", content := document },
      { path := "test/api.test.js", content := js (apiTestModule fw b emitted a) },
      { path := s!"test/fixtures/api/{b.package}.json", content := jsonFile digest (apiFixtures flows a allRuns) }]
  -- What whoever writes the rest is told: each node with no transform and each interface with no default, with its
  -- directions. It is prose for a reader, and decides no byte of the code.
  let toldJson := fun (ts : List Term) => Json.arr (ts.map (fun t =>
    Json.mkObj [("term", .str t.term), ("label", .str t.label), ("comment", .str t.comment)])).toArray
  let directions := Json.mkObj [
    ("generated", generatedJson digest), ("binding", .str b.name), ("profile", .str b.profile.name), ("digest", .str b.digest),
    ("bodies", .arr (written.map (fun (f, n) => Json.mkObj [("flow", .str f.name), ("node", .str n.name),
      ("kind", .str (if n.kind == .relation then "relation" else "effect")), ("file", .str (bodyPath emitted f n)),
      ("directions", toldJson (b.bodyDirections top.name f.name n.name))])).toArray),
    ("provided", .arr ((ds.filter (fun d => (defaultOf b d.name).isNone)).map (fun d => Json.mkObj [("interface", .str d.name),
      ("directions", toldJson [b.answers d.name])])).toArray)]
  files := files ++ [{ path := "flow-directions.json", content := directions.pretty ++ "\n" }]
  files := files ++ (← examplesFiles digest emitted top b)
  if !judgedBodies.isEmpty then
    files := files ++ [{ path := "scripts/examples.js", content := js (examplesScript (judgedBodies.map (fun (f, n) =>
      (f.name, n.name, "../" ++ bodyPath emitted f n, nodeFn f n, s!"../src/{flowStem emitted f}.js")))) }]
    if breaks then
      files := files ++ [{ path := "scripts/mutation.js", content := js (mutationScript (judgedBodies.map (fun (f, n) => (s!"{f.name}/{n.name}", bodyPath emitted f n)))) }]
  let sorted := (files.toArray.qsort (fun a b => a.path < b.path)).toList
  -- Two files at one path would be one file, and the other's tests would be gone without a word.
  if let some twice := (sorted.zip (sorted.drop 1)).find? (fun (a, b) => a.path == b.path) then
    throw s!"two files of the package would both be {twice.1.path}: rename the flow or the node that gives it its name"
  let manifest := Json.mkObj [
    ("generated", generatedJson digest), ("generator", .str version), ("digest", .str digest),
    ("flow", .str top.name), ("flows", .arr (emitted.map (fun f => Json.str f.name)).toArray),
    ("binding", b.words), ("bound", boundJson b), ("bindingDigest", .str b.digest), ("verdict", .str verdict), ("tests", testsJson emitted top b),
    ("bodies", .arr (written.map (fun (f, n) => Json.mkObj [("path", .str (bodyPath emitted f n)),
      -- As it is before it is written, so that a judge can tell a fault of the body from one of the machine.
      ("stub", .str (((sorted.find? (·.path == bodyPath emitted f n)).map (·.content)).getD "")), ("flow", .str f.name), ("node", .str n.name),
      ("directions", .arr ((b.bodyDirections top.name f.name n.name).map (fun t => Json.str t.term)).toArray),
      ("brief", briefJson n ["src/types.js"])])).toArray),
    ("files", .arr (sorted.map (fun f => Json.mkObj ([("path", .str f.path), ("sha256", .str (sha256Text f.content))]
      ++ (if f.once then [("once", .bool true)] else [])))).toArray),
    ("provided", providedManifest b ds),
    ("missing", .arr (missing.map Missing.toJson).toArray),
    ("cut", .arr (cut.map Json.str).toArray)]
  let manifestFile : File := { path := "flow-manifest.json", content := manifest.pretty ++ "\n" }
  pure (((sorted ++ [manifestFile]).toArray.qsort (fun a b => a.path < b.path)).toList)

end Emit.Js
