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
def commonModule (lib : String) (flows : List Flow) (ds : List Provided) : M String := do
  let mut provided : List (List String) := []
  for d in ds do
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
    ++ impl "impl Provided for Answers" provided ++ "\n\n" ++ impl "impl Supplied for Given" supplied ++ "\n")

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
