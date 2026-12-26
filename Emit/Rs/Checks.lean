import Emit.Rs.Codec
import Emit.Fixtures
/-!
A package's own tests: Rust that reads Lean's fixtures with the package's JSON and holds the package to them. Each
fixture file has one test, which tries every case and fails with the name of each case that differs.
-/
namespace Emit.Rs
open Flow
open Lean (Json)

/-- Whether reading a value of the type from its own JSON can give another value: an optional of any JSON reads
JSON's null as nothing. -/
partial def jsonLoses : Ty → Bool
  | .list t | .set t => jsonLoses t
  | .map k v => jsonLoses k || jsonLoses v
  | .record fs => fs.toList.any (fun (_, t) => jsonLoses t)
  | .union cs => Ty.optOf? (.union cs) == some .opaque || cs.toList.any (fun (_, t) => jsonLoses t)
  | _ => false

def testAllowed : String := "#![allow(dead_code, unused_imports, unused_variables, unused_parens, unreachable_code, non_snake_case)]"

def testUses (lib : String) : List String :=
  [s!"use {lib}::provided::Provided;", s!"use {lib}::rest::" ++ "{Context, Fault, NoAnswer, Rest};", s!"use {lib}::rt::Wire;",
   s!"use {lib}::supplied::Supplied;", s!"use {lib}::" ++ "{json, rt, types};"]

/-- `tests/common/mod.rs`, without its header: what every test file uses, and what answers from a fixture. -/
def commonModule (lib : String) (flows : List Flow) (ds : List Provided) (defaultOf : String → Option Default) : M String := do
  let mut provided : List (List String) := []
  let mut lacking : List (List String) := []
  for d in ds do
    if (defaultOf d.name).isNone then lacking := lacking ++ [[(← providedSig d) ++ " {", "    None", "}"]]
    let names := providedParams d
    let given := (d.params.names.zip names).map (fun (p, n) => s!"({rsString p}, {n}.to_json())")
    provided := provided ++ [[(← providedSig d) ++ " {",
      s!"    Wire::from_json(self.answer({rsString d.name}, &[{", ".intercalate given}])?).ok()", "}"]]
  let mut supplied : List (List String) := []
  for f in flows do
    for n in f.nodes.filter isSupplied do
      let inT ← tyName (inputHint n) n.inTy
      let outT ← tyName (outputHint n) (.union n.outW)
      supplied := supplied ++ [[s!"fn {suppliedMethod flows f n}(&self, input: &{inT}) -> Option<{outT}> " ++ "{",
        s!"    self.answer({rsString f.name}, {rsString n.name}, input)", "}"]]
  let between := fun (blocks : List (List String)) => "\n\n".intercalate (blocks.map (fun b => "\n".intercalate (indent b)))
  let impl := fun (head : String) (blocks : List (List String)) =>
    if blocks.isEmpty then head ++ " {}" else head ++ " {\n" ++ between blocks ++ "\n}"
  pure ("\n".intercalate (["//! What every test file uses: a fixture file's cases, JSON compared as text, and what answers from a fixture.",
      testAllowed, ""] ++ testUses lib) ++ "\n\n" ++ commonSource ++ "\n"
    ++ impl "impl Provided for Answers" provided ++ "\n\n" ++ impl "impl Supplied for Given" supplied ++ "\n\n"
    ++ "/// The package's own answer for each provided interface that has one, and no answer for the others.\npub struct Defaults;\n\n"
    ++ impl "impl Provided for Defaults" lacking ++ "\n")

/-- The lines that hold a node's edges and what the edge taken gives to a case. `input`, `output` and `cx` are bound. -/
def edgeLines (f : Flow) (n : Node) : M (List String) := do
  let mut arms : List String := []
  for (c, ct) in n.out.toList do
    for e in edgesOn f n c do
      if e.each.isSome then continue
      let pattern ← casePattern (outputHint n) n.outW c "v_out"
      let payload := if ct == Ty.unit then "&rt::Unit" else "v_out"
      arms := arms ++ [s!"(Some({rsString e.name}), {pattern}) => flow::{bindFn f e}(&input, {payload}, &cx).map_err(common::lacking)?.to_json(),"]
  pure ([s!"let edges = flow::{edgesFn f n}(&input, &output, &cx).map_err(common::lacking)?;",
    "match part(case, \"edge\").as_str() {",
    "    Some(edge) => {",
    "        if edges != [edge] {",
    "            return Err(format!(\"the edges that hold are {:?}, not {} alone\", edges, edge));",
    "        }",
    "    }",
    "    None => {",
    "        if edges.len() == 1 {",
    "            return Err(format!(\"the edge {} holds alone, and none should\", edges[0]));",
    "        }",
    "    }",
    "}",
    "let next = part(case, \"next\");",
    "if next.get(\"node\").is_some() {",
    "    let bound: json::Value = match (part(case, \"edge\").as_str(), &output) {"]
    ++ indent (indent (arms ++ ["_ => return Err(\"the edge isn't one of the output's case\".to_string()),"]))
    ++ ["    };", "    same(\"what the edge gives\", &bound, part(next, \"input\"))?;", "}", "Ok(())"])

/-- One test: every case of a fixture file, each held by `body`, which sees `file` and `case`. -/
def fileTest (name doc path : String) (body : List String) : List String :=
  [s!"/// {docText doc}", "#[test]", s!"fn {name}() " ++ "{", s!"    each({rsString path}, &|file, case| " ++ "{"]
    ++ indent (indent body) ++ ["    });", "}"]

/-- `tests/flow_<flow>.rs`, without its header: a test for each fixture file of the flow. -/
def flowTestModule (lib : String) (mods : List (String × String)) (f : Flow) (nodes : List Node) : M String := do
  let mut tests : List (List String) := []
  let cx := ["let answers = common::Answers::of(file, case);", "let given = common::Given::of(case);", "let cx = Context::new(&answers, &given);"]
  for n in nodes do
    let inT ← tyName (inputHint n) n.inTy
    let outT ← tyName (outputHint n) (.union n.outW)
    let path := s!"{f.name}/nodes/{n.name}.json"
    let edges ← edgeLines f n
    if isSupplied n then
      tests := tests ++ [fileTest s!"node_{nodeName f n}" s!"The node {n.name}: its ensures as a check, and its edges, held to what Lean's evaluator gives." path
        (cx ++ [s!"let input = <{inT} as Wire>::from_json(part(case, \"in\"))?;",
          s!"let output = <{outT} as Wire>::from_json(part(case, \"out\"))?;",
          "same(\"the output written again\", &output.to_json(), part(case, \"out\"))?;",
          s!"let holds = flow::{ensuresFn f n}(&input, &output, &cx).map_err(common::lacking)?;",
          "if Some(holds) != part(case, \"holds\").as_bool() {",
          "    return Err(format!(\"ensures is {}, and Lean says otherwise\", holds));", "}",
          "if !holds {", "    return Ok(());", "}"] ++ edges)]
    else
      tests := tests ++ [fileTest s!"node_{nodeName f n}" s!"The node {n.name}, held to what Lean's evaluator gives." path
        (cx ++ [s!"let input = <{inT} as Wire>::from_json(part(case, \"in\"))?;",
          "same(\"the input written again\", &input.to_json(), part(case, \"in\"))?;",
          s!"let output = flow::{nodeFn f n}(&input, &cx).map_err(common::lacking)?;",
          "same(\"the output\", &output.to_json(), part(case, \"out\"))?;",
          s!"let read = <{outT} as Wire>::from_json(part(case, \"out\"))?;"]
          ++ (if jsonLoses (.union n.outW) then ["same(\"the output read and written again\", &read.to_json(), part(case, \"out\"))?;"]
            else ["if read != output {", "    return Err(\"the output read from JSON isn't the output\".to_string());", "}"])
          ++ edges)]
  tests := tests ++ [fileTest "run" s!"Whole runs of {f.name}, held to how Lean's evaluator says each rests." s!"{f.name}/run.json"
    ["common::check_run(file, case, &|input, cx| flow::run(input, cx))"]]
  let head := [s!"//! The flow {docText f.name}, held to Lean's fixtures.", testAllowed, "", "mod common;", "",
    "use common::{each, part, same};", s!"use {lib}::flows::{ident (flowMod mods f.name)} as flow;"] ++ testUses lib
  pure ("\n\n".intercalate ((head :: tests).map (fun b => "\n".intercalate b)) ++ "\n")

/-- `tests/provided.rs`, without its header: each interface's contract as Lean checks it, and each default held to its
type, its contract, and what Lean knows of its answer. `later` is which instant the binding's direction gives. -/
def providedTestModule (lib : String) (ds : List Provided) (defaultOf : String → Option Default) (later : Bool) : M String := do
  let mut tests : List (List String) := []
  let names := distinctBy "_" (ds.map (fun d => snake d.name))
  for (name, d) in names.zip ds do
    let (types, resT) ← providedTypes d
    let params := providedParams d
    let vars := params.map (fun n => "v_" ++ n.replace "r#" "")
    let reads := (d.params.names.zip (vars.zip types)).map (fun (p, v, t) =>
      s!"let {v} = <{t} as Wire>::from_json(part(part(case, \"in\"), {rsString p}))?;")
    let args := ", ".intercalate (vars.map ("&" ++ ·))
    let cx := ["let defaults = common::Defaults;", s!"let bodies = {lib}::supplied::Bodies;", "let cx = Context::new(&defaults, &bodies);"]
    let keeps := if d.ensures.isNone then [] else [
      "for tried in part(case, \"keeps\").as_array().cloned().unwrap_or_default().iter() {",
      s!"    let out = <{resT} as Wire>::from_json(part(tried, \"out\"))?;",
      s!"    let holds = {lib}::provided::{contractFn d}({args}, &out, &cx).map_err(common::lacking)?;",
      "    if Some(holds) != part(tried, \"holds\").as_bool() {",
      "        return Err(format!(\"the contract is {} for {}, and Lean says otherwise\", holds, part(tried, \"out\").text()));",
      "    }", "}"]
    let fn := providedFn d.name
    let body := match defaultOf d.name with
      | none => cx ++ reads ++ keeps ++ ["Ok(())"]
      | some _ =>
        cx ++ reads ++ keeps ++ [
        s!"let result: {resT} = match defaults.{fn}({args}) " ++ "{",
        "    Some(result) => result,",
        "    None => return Ok(()), // a default may have no answer for some arguments",
        "};",
        "let written = result.to_json();",
        s!"let read = <{resT} as Wire>::from_json(&written)?;",
        "same(\"the answer read and written again\", &read.to_json(), &written)?;"]
        ++ (if d.ensures.isSome then [
        s!"if !{lib}::provided::{contractFn d}({args}, &result, &cx).map_err(common::lacking)? " ++ "{",
        "    return Err(format!(\"the default breaks the contract: {}\", written.text()));", "}"] else [])
        ++ (if d.name == "zone.to_instant" && d.params.names == ["date", "time", "zone"] then [
        "match part(case, \"comes\").as_str() {",
        "    Some(\"never\") => {",
        "        if result.is_some() {",
        "            return Err(format!(\"a local time that never comes has the instant {}\", written.text()));",
        "        }",
        "    }",
        "    Some(_) => {",
        "        if result.is_none() {",
        "            return Err(\"a local time that comes has no instant\".to_string());",
        "        }",
        "    }",
        "    None => {}",
        "}",
        "if part(case, \"comes\").as_str() == Some(\"twice\") {",
        "    use chrono::{Offset, TimeZone};",
        s!"    // The binding's direction: of the two instants, the {if later then "later" else "earlier"}.",
        "    let zone: chrono_tz::Tz = v_zone.parse().map_err(|_| \"the crate has no data for this time zone\".to_string())?;",
        "    let found: i128 = result.map(|instant| instant.nanos()).unwrap_or(0);",
        "    let wall = |nanos: i128| -> Option<i128> {",
        "        let moment = chrono::DateTime::from_timestamp(i64::try_from(nanos.div_euclid(1_000_000_000)).ok()?, 0)?.naive_utc();",
        "        Some(nanos + zone.offset_from_utc_datetime(&moment).fix().local_minus_utc() as i128 * 1_000_000_000)",
        "    };",
        "    let steps: [i128; 6] = [-7200, -3600, -1800, 1800, 3600, 7200];",
        "    let other: Vec<bool> = steps.iter().filter(|step| wall(found + **step * 1_000_000_000) == wall(found)).map(|step| *step < 0).collect();",
        s!"    if other != [{later}] " ++ "{",
        s!"        return Err(format!(\"of the two instants, {"{}"} isn't the {if later then "later" else "earlier"}\", written.text()));",
        "    }",
        "}"] else [])
        ++ ["if case.get(\"out\").is_some() {", "    same(\"the answer\", &written, part(case, \"out\"))?;", "}",
        s!"match defaults.{fn}({args}) " ++ "{",
        "    Some(again) => same(\"the answer when asked again\", &again.to_json(), &written),",
        "    None => Err(\"no answer when asked again\".to_string()),", "}"]
    let doc := match defaultOf d.name with
      | none => s!"{d.name} has no default" ++ (if d.ensures.isSome then ": its contract is checked as Lean checks it." else ": its arguments are read.")
      | some _ => s!"The default for {d.name}: a result is of the interface's type"
        ++ (if d.ensures.isSome then ", keeps its contract, which is checked as Lean checks it" else "")
        ++ (if d.name == "hash.sha256" then ", is the digest Lean computes" else "") ++ ", and is the same when asked again."
    tests := tests ++ [fileTest name doc s!"provided/{d.name}.json" body]
  let head := ["//! The provided interfaces: each contract, and each default the binding's directions give.", testAllowed, "", "mod common;", "",
    "use common::{each, part, same};"] ++ testUses lib
  pure ("\n\n".intercalate ((head :: tests).map (fun b => "\n".intercalate b)) ++ "\n")

/-- `tests/bodies.rs`, without its header: each body, held to its node's types and `ensures` on the node's fixture
inputs. A body that has no answer yet passes. -/
def bodiesTestModule (lib : String) (mods : List (String × String)) (flows : List Flow) : M String := do
  let mut tests : List (List String) := []
  let written := flows.flatMap (fun f => (f.nodes.filter isSupplied).map (fun n => (f, n)))
  let names := distinctBy "_" (written.map (fun (f, n) => s!"{flowMod mods f.name}_{nodeName f n}"))
  for (name, f, n) in names.zip written do
    let inT ← tyName (inputHint n) n.inTy
    let outT ← tyName (outputHint n) (.union n.outW)
    let flowPath := s!"{lib}::flows::{ident (flowMod mods f.name)}"
    tests := tests ++ [fileTest name s!"The body of {n.name} in {f.name}, held to the node's types and its ensures." s!"{f.name}/nodes/{n.name}.json"
      ([s!"let input = <{inT} as Wire>::from_json(part(case, \"in\"))?;",
        s!"let output: {outT} = match {lib}::bodies::{ident (flowMod mods f.name)}::{ident (nodeName f n)}::body(&input) " ++ "{",
        "    Some(output) => output,",
        "    None => return Ok(()), // no answer, or no body yet",
        "};",
        "let written = output.to_json();",
        s!"let read = <{outT} as Wire>::from_json(&written)?;",
        "same(\"the output read and written again\", &read.to_json(), &written)?;",
        "let defaults = common::Defaults;", s!"let bodies = {lib}::supplied::Bodies;", "let cx = Context::new(&defaults, &bodies);",
        s!"match {flowPath}::{ensuresFn f n}(&input, &output, &cx) " ++ "{",
        "    Ok(true) => Ok(()),",
        "    Ok(false) => Err(format!(\"the body's output breaks the node's ensures: {}\", written.text())),",
        "    Err(_) => Ok(()), // a provided interface has no default",
        "}"])]
  let head := ["//! The bodies, each held to its node's types and its ensures.", testAllowed, "", "mod common;", "",
    "use common::{each, part, same};"] ++ testUses lib
  pure ("\n\n".intercalate ((head :: tests).map (fun b => "\n".intercalate b)) ++ "\n")

/-- `tests/reads.rs`, without its header. -/
def readsTestModule (lib : String) (flows : List Flow) : M String := do
  let mut arms : List String := []
  for f in flows do
    for n in f.nodes do
      let inT ← tyName (inputHint n) n.inTy
      arms := arms ++ [s!"(Some({rsString f.name}), Some({rsString n.name})) => <{inT} as Wire>::from_json(given).map(|value| value.to_json()),"]
  let test := fileTest "reads" "A node's input as a caller might send it: what Lean reads is read to the same value, and what Lean refuses is refused." "reads.json"
    (["let given = part(case, \"json\");",
      "let read: Result<json::Value, String> = match (part(case, \"flow\").as_str(), part(case, \"node\").as_str()) {"]
      ++ indent (arms ++ ["_ => return Err(\"the package has no such node\".to_string()),"]) ++ ["};",
      "if part(case, \"refused\").as_bool() == Some(true) {",
      "    return match read {",
      "        Ok(value) => Err(format!(\"read as {}, and Lean refuses it\", value.text())),",
      "        Err(_) => Ok(()),",
      "    };",
      "}",
      "same(\"the value\", &read?, part(case, \"value\"))"])
  let head := ["//! Every node's input, read from JSON as Lean reads it.", testAllowed, "", "mod common;", "", "use common::{each, part, same};"] ++ testUses lib
  pure ("\n\n".intercalate ([head, test].map (fun b => "\n".intercalate b)) ++ "\n")

/-- `tests/scalars.rs`, without its header. -/
def scalarsTestModule (lib : String) (scalars : List Scalar) : String :=
  let arms := scalars.map (fun s => s!"Some({rsString s.name}) => <{scalarType s} as Wire>::from_json(given).map(|value| value.to_json()),")
  let test := fileTest "scalars" "Each scalar type's JSON: what Lean reads is read to the same value, and what Lean refuses is refused." "scalars.json"
    (["let given = part(case, \"json\");", "let read: Result<json::Value, String> = match part(case, \"type\").as_str() {"]
      ++ indent (arms ++ ["_ => return Err(\"the package has no such scalar type\".to_string()),"]) ++ ["};",
      "if part(case, \"refused\").as_bool() == Some(true) {",
      "    return match read {",
      "        Ok(value) => Err(format!(\"read as {}, and Lean refuses it\", value.text())),",
      "        Err(_) => Ok(()),",
      "    };",
      "}",
      "same(\"the value\", &read?, part(case, \"value\"))"])
  let head := ["//! Every scalar type the package holds, read from JSON as Lean reads it.", testAllowed, "", "mod common;", "", "use common::{each, part, same};"] ++ testUses lib
  "\n\n".intercalate ([head, test].map (fun b => "\n".intercalate b)) ++ "\n"

end Emit.Rs
