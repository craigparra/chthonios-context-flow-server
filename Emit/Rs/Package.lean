import Emit.Binding
import Emit.Examples
import Emit.File
import Emit.Graph
import Emit.Fixtures
import Emit.Sha256
import Emit.Rs.Vocabulary
import Emit.Rs.Checks
import Emit.Rs.Library
import Emit.Rs.Api
/-!
A whole Rust package for a flow: `Cargo.toml`, the library, its tests and their fixtures, and a manifest that lists
every file with its SHA-256.
-/
namespace Emit.Rs
open Flow
open Lean (Json)

/-- Whether a path is of a file made once and then left alone: a body, which is the reader's to write. -/
def isBody (path : String) : Bool :=
  match path.splitOn "/" with
  | ["src", "bodies", _, file] => file.endsWith ".rs"
  | _ => false

/-- What the package answers an interface with, or none where the direction leaves it to whoever uses the package. -/
def defaultOf (b : Binding) (interface : String) : Option Default := libraryDefault (b.answers interface).term interface

def bodyPath (mods : List (String × String)) (f : Flow) (n : Node) : String :=
  s!"src/bodies/{flowMod mods f.name}/{nodeName f n}.rs"

/-- A node's body file: made once, with a function that has no answer yet. -/
def bodyFile (b : Binding) (mods : List (String × String)) (top : String) (f : Flow) (n : Node) : M File := do
  let inT ← tyName (inputHint n) n.inTy
  let outT ← tyName (outputHint n) (.union n.outW)
  let kind := if n.kind == .relation then "relation" else "effect"
  let told := match b.bodyDirections top f.name n.name with
    | [] => []
    | told => ["//", s!"// Directions, from the binding {docText b.name}:"] ++ told.map (fun t => s!"// - {docText t.term}: {docText t.comment}")
  let lines := [s!"// Made once by flow emit, and never written again. This file is yours: write the body of {docText n.name} here.",
    "//", s!"// The {kind} node {docText n.name} of {docText f.name}. It takes {inT} and gives {outT}.",
    "// Give `Ok(None)` when there is no answer: the run rests there, unanswered. Give a failure to stop the run.",
    "// Until the body is written it gives the failure below, which says so."] ++ told ++ [
    "#![allow(unused_imports, unused_variables)]", "", "use crate::rest::Fault;", "use crate::{rt, types};", "",
    s!"pub fn body(input: &{inT}) -> Result<Option<{outT}>, Fault> " ++ "{",
    s!"    Err(Fault::NoBody " ++ "{ " ++ s!"flow: {rsString f.name}, node: {rsString n.name}" ++ " })", "}"]
  pure { path := bodyPath mods f n, content := "\n".intercalate lines ++ "\n", once := true }

/-- `src/bodies.rs`, without its header: a module for each flow that has a body, and in it one for each body. -/
def bodiesModule (mods : List (String × String)) (flows : List Flow) : String :=
  let blocks := (flows.filter (fun f => f.nodes.any isSupplied)).map (fun f =>
    [s!"/// The bodies of {docText f.name}.", s!"pub mod {ident (flowMod mods f.name)} " ++ "{"]
      ++ indent ((f.nodes.filter isSupplied).map (fun n => s!"pub mod {ident (nodeName f n)};")) ++ ["}"])
  "\n\n".intercalate ((["//! The bodies the graph doesn't give: one file for each effect or relation node, each written once."] :: blocks).map
    (fun b => "\n".intercalate b)) ++ "\n"

/-- A name a package exports, checked: the flows it stands for, each with the type of its input. -/
structure Exported where
  name : String
  flows : List (Flow × String)
  /-- The trait the inputs of the name's flows have, where it stands for several. -/
  trait_ : String := ""

/-- The names at the root of a package's library, which no export may take. -/
def rootNames : List String :=
  ["bodies", "codec", "exports", "flows", "json", "ops", "provided", "rest", "rt", "supplied", "types", "run",
   "Bodies", "Context", "Fault", "Held", "NoAnswer", "Provided", "Rest", "Standard", "Supplied"]

/-- The binding's exports, or why one can't be. `inputs` gives each flow's input type with its Rust type. -/
def checkExports (b : Binding) (emitted : List Flow) (inputs : List (String × Ty × String)) : Except String (List Exported) := do
  let mut out : List Exported := []
  for e in b.exports do
    let n := e.name
    if n.isEmpty || !n.toList.all (fun c => c.isAlphanum || c == '_') || (n.toList.head?.map Char.isDigit).getD true then
      throw s!"the binding: {n} can't be a name the package exports. Use letters, digits and _, not starting with a digit"
    if rsKeywords.contains n || n == "_" then throw s!"the binding: {n} is a word Rust keeps for itself, so the package can't export it"
    if rootNames.contains n then throw s!"the binding: the package has {n} already. Export the flow under another name"
    if out.any (·.name.toLower == n.toLower) then throw s!"the binding: {n} is exported twice"
    let mut flows : List (Flow × String) := []
    let mut types : List Ty := []
    for name in e.flows do
      let f ← match emitted.find? (·.name == name.toLower) with
        | some f => pure f
        | none => throw s!"the binding: {n} stands for the flow {name.toLower}, which the package doesn't hold. It holds {", ".intercalate (emitted.map (·.name))}"
      if flows.any (·.1.name == f.name) then throw s!"the binding: {n} stands for the flow {f.name} twice"
      let (ty, rust) := ((inputs.find? (·.1 == f.name)).map (·.2)).getD (.bool, "bool")
      if let some (g, _) := (flows.zip types).find? (·.2 == ty) then
        throw s!"the binding: {n} stands for {g.1.name} and {f.name}, which both take {rust}, so no value says which flow it is for"
      flows := flows ++ [(f, rust)]
      types := types ++ [ty]
    out := out ++ [{ name := n, flows }]
  -- In the order of their names, so that the order they were written in changes no byte.
  let sorted := (out.toArray.qsort (fun x y => x.name < y.name)).toList
  -- Two names can give one trait, as a_b and a__b do, so each gets its own.
  let traits := distinctBy "" (sorted.map (fun e => camel e.name ++ "Input")) (rootNames ++ sorted.map (·.name))
  pure ((sorted.zip traits).map (fun (e, t) => { e with trait_ := t }))

def exportTrait (e : Exported) : String := e.trait_

/-- `src/exports.rs`, without its header. One name for one flow is that flow's `run`. One name for several is a
function over a trait, which the input of each of those flows has. -/
def exportsModule (mods : List (String × String)) (b : Binding) (exports : List Exported) : String :=
  let listed := fun (parts : List String) (last : String) => match parts.reverse with
    | [] => ""
    | [one] => one
    | final :: rest => ", ".intercalate rest.reverse ++ s!" {last} " ++ final
  let run := fun (f : Flow) => s!"flows::{ident (flowMod mods f.name)}::run"
  let blocks := exports.flatMap (fun e =>
    match e.flows with
    | [(f, rust)] => [[s!"/// Runs {docText f.name}, until the run rests.",
        s!"pub fn {e.name}(input: &{rust}, cx: &Context) -> Result<Rest, Fault> " ++ "{", s!"    {run f}(input, cx)", "}"]]
    | several =>
      [[s!"/// What `{e.name}` takes: the input of {listed (several.map (fun (f, _) => docText f.name)) "or"}.",
        s!"pub trait {exportTrait e} " ++ "{", "    /// Runs the flow this is the input of, until the run rests.",
        "    fn rest(&self, cx: &Context) -> Result<Rest, Fault>;", "}"]]
      ++ several.map (fun (f, rust) => [s!"impl {exportTrait e} for {rust} " ++ "{",
        "    fn rest(&self, cx: &Context) -> Result<Rest, Fault> {", s!"        {run f}(self, cx)", "    }", "}"])
      ++ [[s!"/// Runs {listed (several.map (fun (f, rust) => s!"{docText f.name} when given {rust}")) "and"}, until the run rests.",
        s!"pub fn {e.name}<I: {exportTrait e}>(input: &I, cx: &Context) -> Result<Rest, Fault> " ++ "{",
        s!"    <I as {exportTrait e}>::rest(input, cx)", "}"]])
  let head := [s!"//! The names {docText b.package} exports, as its binding gives them.", allowed, "",
    "use crate::rest::{Context, Fault, Rest};", "use crate::{flows, rt, types};"]
  "\n\n".intercalate ((head :: blocks).map (fun b => "\n".intercalate b)) ++ "\n"

/-- `tests/exports.rs`, without its header: each exported name, held to the run fixtures of each flow it stands for. -/
def exportsTestModule (lib : String) (mods : List (String × String)) (exports : List Exported) : String :=
  let pairs := exports.flatMap (fun e => e.flows.map (fun (f, rust) => (e, f, rust)))
  let names := distinctBy "_" (pairs.map (fun (e, f, _) => s!"{snake e.name}_of_{flowMod mods f.name}"))
  let tests := (names.zip pairs).map (fun (name, e, f, rust) =>
    fileTest name s!"{e.name}, given an input of {f.name}, rests as Lean's evaluator says {f.name} does." s!"{f.name}/run.json"
      [s!"common::check_run::<{rust}>(file, case, &|input, cx| ::{lib}::{e.name}(input, cx))"])
  let head := ["//! The names the package exports, held to the run fixtures of the flows they stand for.", testAllowed, "", "mod common;", "",
    "use common::{each, part, same};"] ++ testUses lib
  "\n\n".intercalate ((head :: tests).map (fun b => "\n".intercalate b)) ++ "\n"

/-- Every file of the package for `flowName`, in order of path, with the manifest. `verdict` is what the check found:
`sound` or `open`. -/
def package (file : Json) (flows : List Flow) (flowName : String) (b : Binding) (verdict : String) :
    Except String (List File) := do
  let top ← match findFlow flows flowName.toLower with
    | some f => pure f
    | none => throw s!"no flow {flowName}"
  let digest := digestOf file
  let emitted := flowsFor flows top
  let commands ← checkCommands b flows emitted
  let served ← checkApi b flows emitted
  let mods := flowMods emitted
  let lib := libName b.package
  let ds ← calledProvided emitted
  -- A default is written for the standard set's own signature, so a flow's own interface of that name has none.
  let defaultOf := fun (_ : Binding) (name : String) =>
    if ds.all (fun d => d.name != name || standardProvided.contains d) then defaultOf b name else none
  let later := (b.answers "zone.to_instant").term == "flow-bind-rs:chrono-tz-later-instant"
  let written := emitted.flatMap (fun f => (f.nodes.filter isSupplied).map (fun n => (f, n)))
  -- The nodes whose bodies a judge holds to examples, and whether the profile says how they are broken.
  let judged := (← judgedNodes emitted top b).map (fun (f, n, _, _) => (f, n))
  let breaks := !judged.isEmpty && (b.profile.mutation.bind (fun m => b.vocabulary.testing.mutation.lookup m.term)).isSome
  let ((modules, bodies, providedText, suppliedText, inputs, common, flowTests, readsTest, providedTest, bodiesTest, lacking, examplesText), nm) ← (do
      nameAll emitted
      nameProvided ds
      let modules ← emitted.mapM (fun f => do pure (f, ← flowModule flows mods f))
      let bodies ← written.mapM (fun (f, n) => bodyFile b mods top.name f n)
      let providedText ← providedModule b (defaultOf b) ds
      let suppliedText ← suppliedModule emitted (fun f n =>
        some s!"crate::bodies::{ident (flowMod mods f.name)}::{ident (nodeName f n)}::body")
      -- The type of each flow's input, for a name that stands for several flows.
      let inputs ← emitted.mapM (fun f => do
        match f.node? f.start with
        | some n => pure (f.name, n.inTy, ← tyName (inputHint n) n.inTy)
        | none => pure (f.name, Ty.bool, "bool"))
      let common ← commonModule lib emitted ds (defaultOf b)
      let flowTests ← emitted.mapM (fun f => do
        pure (f, ← flowTestModule lib mods f (f.nodes.filter (fun n => n.kind == .function || isSupplied n))))
      let readsTest ← readsTestModule lib emitted
      let providedTest ← providedTestModule lib ds (defaultOf b) later
      let bodiesTest ← bodiesTestModule lib mods emitted
      let lacking ← lackingMethods ds (defaultOf b)
      let examplesText ← examplesProgram lib mods judged
      pure (modules, bodies, providedText, suppliedText, inputs, common, flowTests, readsTest, providedTest, bodiesTest, lacking, examplesText) : M _).run {}
  let exports ← checkExports b emitted inputs
  let standard := ds.all (fun d => (defaultOf b d.name).isSome)
  let rs := fun (text : String) => headerLine digest ++ "\n" ++ text
  let packageVersion := s!"0.0.0+{(digest.take 12).toString}"
  -- A layer's crates are behind its feature, which is on unless whoever builds the package turns it off.
  let layers : List Layer := (if commands.isEmpty then [] else [cliLayer]) ++ (if served.isSome then [apiLayer] else [])
  let needed := sortedNames (["num-bigint"] ++ ds.flatMap (fun d => ((defaultOf b d.name).map (·.crates)).getD []))
  let crateLine := fun (c : String) => s!"{c} = \"={(crates.lookup c).getD "0.0.0"}\""
  let cargo := "\n".intercalate ([
    "# " ++ ((headerLine digest).drop 3).toString, "[package]", s!"name = {rsString b.package}", s!"version = {rsString packageVersion}",
    "edition = \"2021\"", s!"description = {rsString s!"The flow {top.name}, generated by flow emit {version}."}", "publish = false", "",
    "[lib]", s!"name = {rsString lib}", "path = \"src/lib.rs\""] ++ commands.flatMap binTable
    ++ (if judged.isEmpty then [] else exampleTable "examples" examplesProgramPath) ++ (if breaks then exampleTable "mutation" mutationProgramPath else [])
    ++ featureTable layers ++ ["", "[dependencies]"]
    ++ ((needed.map (fun c => (c, crateLine c)) ++ layers.flatMap (·.crates)).toArray.qsort (fun x y => x.1 < y.1)).toList.map (·.2)
    ++ devTable layers ++ [""])
  let exportNames := sortedNames (exports.flatMap (fun e => [e.name] ++ (if e.flows.length > 1 then [exportTrait e] else [])))
  let libText := "\n".intercalate ([s!"//! {docText b.package}: the flow {docText top.name} as a Rust library.", "#![forbid(unsafe_code)]", ""]
    ++ (if served.isSome then ["#[cfg(feature = \"api\")]", "pub mod api;"] else [])
    ++ (if written.isEmpty then [] else ["pub mod bodies;"]) ++ (if commands.isEmpty then [] else ["#[cfg(feature = \"cli\")]", "pub mod cli;"])
    ++ ["pub mod codec;"] ++ (if exports.isEmpty then [] else ["pub mod exports;"])
    ++ ["/// A module for each flow.", "pub mod flows {"] ++ (sortedNames (emitted.map (fun f => flowMod mods f.name))).map (fun m => s!"    pub mod {ident m};")
    ++ ["}", "pub mod json;", "pub mod ops;", "pub mod provided;", "pub mod rest;", "pub mod rt;", "pub mod supplied;", "pub mod types;", ""]
    ++ (if exports.isEmpty then [] else ["pub use exports::{" ++ ", ".intercalate exportNames ++ "};"])
    ++ [s!"pub use provided::{if standard then "{Provided, Standard}" else "Provided"};", "pub use rest::{Context, Fault, Held, NoAnswer, Rest};",
        "pub use supplied::{Bodies, Supplied};", ""])
  let mut files : List File := [
    ⟨"Cargo.toml", cargo, false⟩,
    ⟨"src/lib.rs", rs libText, false⟩,
    ⟨"src/json.rs", rs jsonSource, false⟩,
    ⟨"src/rt.rs", rs rtSource, false⟩,
    ⟨"src/ops.rs", rs opsSource, false⟩,
    ⟨"src/types.rs", rs nm.typesModule, false⟩,
    ⟨"src/codec.rs", rs nm.codecModule, false⟩,
    ⟨"src/rest.rs", rs (nm.restModule standard), false⟩,
    ⟨"src/provided.rs", rs providedText, false⟩,
    ⟨"src/supplied.rs", rs suppliedText, false⟩,
    ⟨"tests/common/mod.rs", rs common, false⟩,
    ⟨"tests/reads.rs", rs readsTest, false⟩,
    ⟨"tests/runtime.rs", rs (runtimeTestModule lib), false⟩] ++ bodies
    ++ (if written.isEmpty then [] else [⟨"src/bodies.rs", rs (bodiesModule mods emitted), false⟩, ⟨"tests/bodies.rs", rs bodiesTest, false⟩])
    ++ (if ds.isEmpty then [] else [⟨"tests/provided.rs", rs providedTest, false⟩])
    ++ ds.map (fun d => ⟨s!"tests/fixtures/provided/{d.name}.json", jsonFile digest (providedFixtures (defaultOf b d.name).isSome d), false⟩)
    ++ (if exports.isEmpty then [] else [⟨"src/exports.rs", rs (exportsModule mods b exports), false⟩,
      ⟨"tests/exports.rs", rs (exportsTestModule lib mods exports), false⟩])
  let mut missing : List Missing := []
  let mut cut : List String := []
  let mut allRuns : List (String × Json) := []
  for (f, text) in modules do
    files := files ++ [⟨s!"src/flows/{flowMod mods f.name}.rs", rs text, false⟩]
    for n in f.nodes do
      if n.kind == .function || isSupplied n then
        let fx := if isSupplied n then suppliedFixtures f n else nodeFixtures f n
        let path := s!"tests/fixtures/{f.name}/nodes/{n.name}.json"
        files := files ++ [⟨path, jsonFile digest fx.json, false⟩]
        missing := missing ++ fx.missing
        if fx.cut then cut := cut ++ [path]
    let (runs, isCut, ms) := runFixtures flows f
    let path := s!"tests/fixtures/{f.name}/run.json"
    files := files ++ [⟨path, jsonFile digest runs, false⟩]
    allRuns := allRuns ++ [(f.name, runs)]
    missing := missing ++ ms
    if isCut then cut := cut ++ [path]
  for (f, text) in flowTests do
    files := files ++ [⟨s!"tests/flow_{flowMod mods f.name}.rs", rs text, false⟩]
  if !nm.scalars.isEmpty then
    files := files ++ [⟨"tests/fixtures/scalars.json", jsonFile digest (scalarFixtures nm.scalars), false⟩,
      ⟨"tests/scalars.rs", rs (scalarsTestModule lib nm.scalars), false⟩]
  files := files ++ [⟨"tests/fixtures/reads.json", jsonFile digest (readFixtures emitted), false⟩]
  -- The layers over the library. Only they know of arguments, streams, content types and statuses.
  let inputOf := fun (f : Flow) => ((inputs.find? (·.1 == f.name)).map (·.2.2)).getD "bool"
  let runsOf := fun (f : Flow) => (allRuns.lookup f.name).getD .null
  if !commands.isEmpty then
    files := files ++ [⟨"src/cli.rs", rs (cliModule b mods (commands.map (fun c => (c, inputOf c.flow))) standard lacking), false⟩,
      ⟨"tests/cli.rs", rs (cliTestModule lib flows mods inputOf commands), false⟩]
      ++ commands.map (fun c => ⟨binPath c, rs (binModule lib c), false⟩)
      ++ commands.map (fun c => ⟨s!"tests/fixtures/cli/{c.name}.json", jsonFile digest (cliFixtures flows c (runsOf c.flow)), false⟩)
  if let some a := served then
    let document := (openApi (typeNames nm) flows a packageVersion).setObjVal! "x-generated" (generatedJson digest)
    files := files ++ [⟨"src/api.rs", rs (apiModule b mods a inputOf), false⟩, ⟨"src/openapi.json", document.pretty ++ "\n", false⟩,
      ⟨"tests/api.rs", rs (apiTestModule lib b flows mods inputOf a), false⟩,
      ⟨s!"tests/fixtures/api/{b.package}.json", jsonFile digest (apiFixtures flows a allRuns), false⟩]
  -- What whoever writes the rest is told: each node with no transform and each interface with no default, with its
  -- directions. It is prose for a reader, and decides no byte of the code.
  let toldJson := fun (ts : List Term) => Json.arr (ts.map (fun t =>
    Json.mkObj [("term", .str t.term), ("label", .str t.label), ("comment", .str t.comment)])).toArray
  let directions := Json.mkObj [
    ("generated", generatedJson digest), ("binding", .str b.name), ("profile", .str b.profile.name), ("digest", .str b.digest),
    ("bodies", .arr (written.map (fun (f, n) => Json.mkObj [("flow", .str f.name), ("node", .str n.name),
      ("kind", .str (if n.kind == .relation then "relation" else "effect")), ("file", .str (bodyPath mods f n)),
      ("directions", toldJson (b.bodyDirections top.name f.name n.name))])).toArray),
    ("provided", .arr ((ds.filter (fun d => (defaultOf b d.name).isNone)).map (fun d => Json.mkObj [("interface", .str d.name),
      ("directions", toldJson [b.answers d.name])])).toArray)]
  files := files ++ [⟨"flow-directions.json", directions.pretty ++ "\n", false⟩]
  -- What each judged body must do, for a judge, and the programs that try it.
  files := files ++ (← examplesFiles digest emitted top b)
  if !judged.isEmpty then
    files := files ++ [⟨examplesProgramPath, rs examplesText, false⟩]
    if breaks then
      files := files ++ [⟨mutationProgramPath, rs (mutationProgram (judged.map (fun (f, n) => (s!"{f.name}/{n.name}", bodyPath mods f n)))), false⟩]
  let sorted := (files.toArray.qsort (fun a b => a.path < b.path)).toList
  -- Two files at one path would be one file, and the other's tests would be gone without a word.
  if let some twice := (sorted.zip (sorted.drop 1)).find? (fun (a, b) => a.path == b.path) then
    throw s!"two files of the package would both be {twice.1.path}: rename the flow or the node that gives it its name"
  let manifest := Json.mkObj [
    ("generated", generatedJson digest), ("generator", .str version), ("digest", .str digest),
    ("flow", .str top.name), ("flows", .arr (emitted.map (fun f => Json.str f.name)).toArray),
    ("binding", b.words), ("bound", boundJson b), ("bindingDigest", .str b.digest), ("verdict", .str verdict), ("tests", testsJson emitted top b),
    ("bodies", .arr (written.map (fun (f, n) => Json.mkObj [("path", .str (bodyPath mods f n)),
      -- As it is before it is written, so that a judge can tell a fault of the body from one of the machine.
      ("stub", .str (((sorted.find? (·.path == bodyPath mods f n)).map (·.content)).getD "")), ("flow", .str f.name), ("node", .str n.name),
      ("directions", .arr ((b.bodyDirections top.name f.name n.name).map (fun t => Json.str t.term)).toArray),
      ("brief", briefJson n ["src/types.rs"])])).toArray),
    ("files", .arr (sorted.map (fun f => Json.mkObj ([("path", .str f.path), ("sha256", .str (sha256Text f.content))]
      ++ (if f.once then [("once", .bool true)] else [])))).toArray),
    ("provided", providedManifest b (defaultOf b) ds),
    ("missing", .arr (missing.map Missing.toJson).toArray),
    ("cut", .arr (cut.map Json.str).toArray)]
  let manifestFile : File := ⟨"flow-manifest.json", manifest.pretty ++ "\n", false⟩
  pure (((sorted ++ [manifestFile]).toArray.qsort (fun a b => a.path < b.path)).toList)

end Emit.Rs
