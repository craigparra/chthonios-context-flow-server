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
  [s!"use ::{lib}::provided::Provided;", s!"use ::{lib}::rest::" ++ "{Context, Fault, NoAnswer, Rest};", s!"use ::{lib}::rt::Wire;",
   s!"use ::{lib}::supplied::Supplied;", s!"use ::{lib}::" ++ "{json, rt, types};"]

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
      supplied := supplied ++ [[s!"fn {suppliedMethod flows f n}(&self, input: &{inT}) -> Result<Option<{outT}>, Fault> " ++ "{",
        s!"    Ok(self.answer({rsString f.name}, {rsString n.name}, input))", "}"]]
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
    "use common::{each, part, same};", s!"use ::{lib}::flows::{ident (flowMod mods f.name)} as flow;"] ++ testUses lib
  pure ("\n\n".intercalate ((head :: tests).map (fun b => "\n".intercalate b)) ++ "\n")

/-- A test of the two defaults of `compress.*` together, which no fixture of Lean's reaches: Lean knows no answer of
either. -/
def compressTest : List String :=
  ["/// Raw DEFLATE both ways: what is deflated inflates to itself whatever its size, and only one whole stream inflates.",
   "#[test]", "fn compress_round_trip() {",
   "    let defaults = common::Defaults;",
   "    let noise = |count: u32, shift: u32| -> Vec<u8> { (0..count).map(|i| (i.wrapping_mul(2654435761) >> shift) as u8).collect() };",
   "    let tried: Vec<Vec<u8>> = vec![Vec::new(), vec![7], noise(8193, 13), vec![b'a'; 300], vec![0u8; 100_000],",
   "        (0..70_000u32).map(|i| (i % 7) as u8).collect(), noise(200_000, 7)];",
   "    for data in tried.iter() {",
   "        let squeezed = defaults.compress_deflate(&rt::Bytes(data.clone())).expect(\"deflate has an answer\");",
   "        assert_eq!(defaults.compress_inflate(&squeezed), Some(Some(rt::Bytes(data.clone()))), \"{} bytes, deflated and inflated\", data.len());",
   "        let mut cut = squeezed.0.clone();",
   "        cut.pop();",
   "        assert_eq!(defaults.compress_inflate(&rt::Bytes(cut)), Some(None), \"the stream of {} bytes, cut short\", data.len());",
   "        let mut more = squeezed.0.clone();",
   "        more.push(0);",
   "        assert_eq!(defaults.compress_inflate(&rt::Bytes(more)), Some(None), \"the stream of {} bytes, with a byte after it\", data.len());",
   "    }",
   "    let stream = |hex: &str| rt::Bytes::from_hex(hex).expect(\"a test's own hex\");",
   "    for empty in [\"0300\", \"010000ffff\"] {",
   "        assert_eq!(defaults.compress_inflate(&stream(empty)), Some(Some(rt::Bytes(Vec::new()))), \"the empty stream {}\", empty);",
   "    }",
   "    for broken in [\"\", \"03\", \"030000\", \"0300ff\", \"ff\"] {",
   "        assert_eq!(defaults.compress_inflate(&stream(broken)), Some(None), \"{} isn't one whole stream\", broken);",
   "    }",
   "}"]

/-- A test that pins how the default of `regex.replace` reads a replacement, so that it can't change unnoticed. -/
def regexTest : List String :=
  ["/// The replacement is read as the crate regex reads one: `$1` and `${name}` are groups, `$$` is a dollar, and a",
   "/// backslash is itself.",
   "#[test]", "fn regex_replacement() {",
   "    let defaults = common::Defaults;",
   "    let replace = |pattern: &str, text: &str, replacement: &str| defaults.regex_replace(&pattern.to_string(), &text.to_string(), &replacement.to_string());",
   "    assert_eq!(replace(\"(\\\\d+)\", \"cost 10\", \"<$1>\"), Some(\"cost <10>\".to_string()));",
   "    assert_eq!(replace(\"(?<n>\\\\d+)\", \"cost 10\", \"${n}0\"), Some(\"cost 100\".to_string()));",
   "    assert_eq!(replace(\"\\\\d+\", \"cost 10\", \"US$$5\"), Some(\"cost US$5\".to_string()));",
   "    assert_eq!(replace(\"(\\\\d+)\", \"cost 10\", \"\\\\1\"), Some(\"cost \\\\1\".to_string()));",
   "    assert_eq!(replace(\"a*\", \"baaac\", \"-\"), Some(\"-b-c-\".to_string()));",
   "    assert_eq!(replace(\"(a\", \"abc\", \"-\"), None);",
   "    assert_eq!(replace(\"(a)\\\\1\", \"aa\", \"-\"), None);",
   "    assert_eq!(replace(\"(?=a)\", \"abc\", \"-\"), None);",
   "    assert_eq!(replace(\"(\\\\d+)\", \"cost 10\", \"$1st\"), Some(\"cost \".to_string()));",
   "    assert_eq!(replace(\"(\\\\d+)\", \"cost 10\", \"${1}st\"), Some(\"cost 10st\".to_string()));",
   "    assert_eq!(replace(\"a$\", \"a\\n\", \"-\"), Some(\"a\\n\".to_string()));",
   "    assert_eq!(replace(\"a\\\\z\", \"a\", \"-\"), Some(\"-\".to_string()));",
   "    assert_eq!(replace(\"a\\\\Z\", \"a\", \"-\"), None);",
   "    assert_eq!(replace(\"\\\\d\", \"\\u{663}\", \"-\"), Some(\"-\".to_string()));",
   "    assert_eq!(replace(\".\", \"\\n\", \"-\"), Some(\"\\n\".to_string()));",
   "}"]

/-- A test of the years the defaults of `zone.*` answer for, which no fixture of Lean's reaches. -/
def zoneYearsTest (instant local_ : Bool) : List String :=
  ["/// The crate's rules for a zone end with 2099: a local time or an instant of 2100 or later has no answer, where a",
   "/// wrong one would be given. Before a zone's first rule, the answer is the zone's local mean time, as its data says.",
   "#[test]", "fn zone_years() {",
   "    let defaults = common::Defaults;"]
  ++ (if instant then [
   "    let instant = |date: &str, time: &str, zone: &str| {",
   "        let date = rt::Date::parse(date).expect(\"a test's own date\");",
   "        let time = rt::Time::parse(time).expect(\"a test's own time\");",
   "        defaults.zone_to_instant(&date, &time, &zone.to_string()).map(|found| found.map(|at| at.text()))",
   "    };",
   "    assert_eq!(instant(\"2099-07-01\", \"12:00:00\", \"America/New_York\"), Some(Some(\"2099-07-01T16:00:00Z\".to_string())));",
   "    assert_eq!(instant(\"2099-01-01\", \"12:00:00\", \"America/New_York\"), Some(Some(\"2099-01-01T17:00:00Z\".to_string())));",
   "    assert_eq!(instant(\"2100-07-01\", \"12:00:00\", \"America/New_York\"), None);",
   "    assert_eq!(instant(\"2100-01-01\", \"00:00:00\", \"UTC\"), None);",
   "    assert_eq!(instant(\"9999-12-31\", \"23:59:59\", \"Europe/Paris\"), None);",
   "    // A local time of 2099 whose instant is of 2100.",
   "    assert_eq!(instant(\"2099-12-31\", \"23:30:00\", \"America/New_York\"), None);",
   "    assert_eq!(instant(\"1800-07-01\", \"12:00:00\", \"America/New_York\"), Some(Some(\"1800-07-01T16:56:02Z\".to_string())));",
   "    assert_eq!(instant(\"0001-01-01\", \"12:00:00\", \"Asia/Tokyo\"), Some(Some(\"0001-01-01T02:41:01Z\".to_string())));"] else [])
  ++ (if local_ then [
   "    let local = |at: &str, zone: &str| {",
   "        let at = rt::Instant::parse(at).expect(\"a test's own instant\");",
   "        defaults.zone_to_local(&at, &zone.to_string()).map(|found| found.map(|wall| wall.to_json().text()))",
   "    };",
   "    assert_eq!(local(\"2099-07-01T16:00:00Z\", \"America/New_York\"), Some(Some(\"{\\\"date\\\":\\\"2099-07-01\\\",\\\"time\\\":\\\"12:00:00\\\"}\".to_string())));",
   "    assert_eq!(local(\"2100-07-01T16:00:00Z\", \"America/New_York\"), None);",
   "    // An instant of 2099 whose local time is of 2100.",
   "    assert_eq!(local(\"2099-12-31T23:30:00Z\", \"Asia/Tokyo\"), None);",
   "    assert_eq!(local(\"1800-07-01T16:56:02Z\", \"America/New_York\"), Some(Some(\"{\\\"date\\\":\\\"1800-07-01\\\",\\\"time\\\":\\\"12:00:00\\\"}\".to_string())));"] else [])
  ++ ["}"]

/-- `tests/runtime.rs`, without its header: what the runtime reads that no fixture of Lean's holds. -/
def runtimeTestModule (lib : String) : String :=
  "\n".intercalate (["//! The runtime's own JSON, where no fixture reaches it.", testAllowed, ""] ++ testUses lib ++ ["",
   "/// A number with an exponent far below zero is read, as Lean reads it, and none of it is computed to say it isn't whole.",
   "#[test]", "fn numbers_with_long_exponents() {",
   "    let whole = |text: &str| json::parse(text).and_then(|j| <rt::BigInt as Wire>::from_json(&j));",
   "    assert_eq!(whole(\"0e-999999\"), Ok(rt::int(0)));",
   "    assert_eq!(whole(\"0.000e-4000000000\"), Ok(rt::int(0)));",
   "    assert!(whole(\"1e-100001\").is_err());",
   "    assert!(whole(\"123456789e-4000000000\").is_err());",
   "    assert_eq!(whole(\"1200e-2\"), Ok(rt::int(12)));",
   "    assert_eq!(whole(\"1.5e1\"), Ok(rt::int(15)));",
   "    assert!(whole(\"1250e-3\").is_err());",
   "    let float = |text: &str| json::parse(text).and_then(|j| <rt::Float64 as Wire>::from_json(&j)).map(|f| f.bits());",
   "    assert_eq!(float(\"1e-100001\"), Ok(0));",
   "    assert_eq!(float(\"1e-100000\"), Ok(0));",
   "    assert!(json::parse(\"1e100000\").is_ok());",
   "    assert!(json::parse(\"1e100001\").is_err());",
   "    assert!(json::parse(\"1e-99999999999999999999\").is_err());",
   "}", "",
   "/// A number is kept as it was written, its digits and its power of ten, so one that nothing reads costs its length:",
   "/// no power of ten is computed and no digit is converted until a typed field asks. It still means what it meant.",
   "#[test]", "fn numbers_cost_their_length() {",
   "    let read = |text: &str| match json::parse(text) {",
   "        Ok(json::Value::Num(n)) => n,",
   "        other => panic!(\"{} is read as {:?}\", text, other.map(|j| j.text())),",
   "    };",
   "    assert_eq!((read(\"1e100000\").digits().to_string(), read(\"1e100000\").scale()), (\"1\".to_string(), -100000));",
   "    assert_eq!((read(\"-12.50e3\").is_negative(), read(\"-12.50e3\").digits().to_string(), read(\"-12.50e3\").scale()), (true, \"1250\".to_string(), -1));",
   "    assert_eq!((read(\"0.050\").digits().to_string(), read(\"0.050\").scale()), (\"50\".to_string(), 3));",
   "    assert_eq!(read(&\"7\".repeat(2_000_000)).digits().len(), 2_000_000);",
   "    // Ten thousand of them, in a field nothing reads, are ten thousand digits held.",
   "    let body = format!(\"{{\\\"unread\\\":[{}]}}\", vec![\"1e100000\"; 10_000].join(\",\"));",
   "    let held: usize = match json::parse(&body).as_ref().map(|j| j.get(\"unread\").and_then(|all| all.as_array())) {",
   "        Ok(Some(all)) => all.iter().map(|one| if let json::Value::Num(n) = one { n.digits().len() } else { usize::MAX / 2 }).sum(),",
   "        _ => panic!(\"the body isn't read\"),",
   "    };",
   "    assert_eq!(held, 10_000);",
   "    // What a number means, and which two are the same, is as it was.",
   "    let whole = |text: &str| json::parse(text).and_then(|j| <rt::BigInt as Wire>::from_json(&j));",
   "    assert_eq!(whole(\"12e3\"), Ok(rt::int(12000)));",
   "    assert_eq!(whole(\"-1.20e2\"), Ok(rt::int(-120)));",
   "    assert_eq!(whole(\"1e30\").map(|i| i.to_string()), Ok(format!(\"1{}\", \"0\".repeat(30))));",
   "    assert_eq!((read(\"12e3\").text(), read(\"-1.20e2\").text(), read(\"1.50\").text(), read(\"1e-12\").text()), (\"12000\".to_string(), \"-120\".to_string(), \"1.5\".to_string(), \"0.0000000001e-2\".to_string()));",
   "    assert!(read(\"1e2\") == read(\"100\") && read(\"10e1\") == read(\"1e2\") && read(\"0.0\") == read(\"0\") && read(\"0e5\") == read(\"0\"));",
   "    assert!(read(\"1.0\") != read(\"1\") && read(\"1e2\") != read(\"101\") && read(\"1e2\") != read(\"-100\") && read(\"1e2\") != read(\"1e3\"));",
   "    let float = |text: &str| json::parse(text).and_then(|j| <rt::Float64 as Wire>::from_json(&j)).map(|f| f.bits());",
   "    assert_eq!(float(\"15e-1\"), float(\"1.5\"));",
   "    assert_eq!(float(\"1e3\"), float(\"1000\"));",
   "    assert!(float(\"1e400\").is_err() && float(\"1e100000\").is_err());",
   "}", "",
   "/// What a command and an API hold a stranger's numbers to, before they are read.",
   "#[test]", "fn numbers_of_a_request() {",
   "    for text in [\"1e9999\", \"[1E-9999, 2e+0001]\", \"{\\\"a\\\":\\\"1e99999 \\\\\\\" 2e123456\\\"}\", \"-0.5\", \"\", \"not json 1e12\"] {",
   "        assert_eq!(json::bounded(text), Ok(()), \"{}\", text);",
   "    }",
   "    assert_eq!(json::bounded(&\"9\".repeat(4300)), Ok(()));",
   "    // The limit of digits is a whole number's, as it is Python's: a number with a point or an exponent is read at any length.",
   "    for text in [format!(\"0.{}\", \"9\".repeat(4299)), format!(\"[\\\"a\\\", -1.{}]\", \"0\".repeat(4300)), format!(\"{}.5\", \"9\".repeat(5000)), format!(\"{}e0\", \"9\".repeat(5000)), format!(\"-{}\", \"9\".repeat(4300))] {",
   "        assert_eq!(json::bounded(&text), Ok(()), \"{}\", text.chars().take(20).collect::<String>());",
   "        assert!(json::parse(&text).is_ok());",
   "    }",
   "    for text in [\"1e10000\".to_string(), \"[0, {\\\"a\\\": 2.5E+00001}]\".to_string(), \"1e-10000\".to_string(), \"9\".repeat(4301), format!(\"[-{}]\", \"9\".repeat(4301)), format!(\"0.{}e10000\", \"9\".repeat(5000))] {",
   "        let refused = json::bounded(&text);",
   "        assert!(matches!(&refused, Err(why) if why.ends_with(\"for a request\")), \"{:?}\", refused);",
   "    }",
   "}", "",
   "/// An answer is compared with what an example asks for as the text the codec writes. Values equal in meaning and",
   "/// written differently are one text or two as they are in every language: a decimal keeps its zeros, any JSON",
   "/// keeps no order of names and one form of a number, and nothing is null.",
   "#[test]", "fn answers_compare_as_the_codec_writes_them() {",
   "    let decimal = |unscaled: i64, scale: u32| rt::Decimal::new(rt::BigInt::from(unscaled), scale).to_json().text();",
   "    assert_eq!(decimal(15, 1), \"\\\"1.5\\\"\");",
   "    assert_eq!(decimal(150, 2), \"\\\"1.50\\\"\");",
   "    let any = |text: &str| rt::Json::parse(text).map(|j| j.to_json().text());",
   "    assert_eq!(any(\"{\\\"b\\\":1,\\\"a\\\":{\\\"y\\\":2,\\\"b\\\":3}}\"), any(\"{\\\"a\\\": {\\\"b\\\": 3, \\\"y\\\": 2}, \\\"b\\\": 1}\"));",
   "    assert_eq!(any(\"[1.50, 1e2, 100.0, 1.0]\"), Some(\"[1.5,100,100,1]\".to_string()));",
   "    assert_eq!(<Option<String> as Wire>::to_json(&None).text(), \"null\");",
   "    assert_eq!(json::parse(\"{\\\"a\\\": null}\").map(|j| j.text()), Ok(\"{\\\"a\\\":null}\".to_string()));",
   "}", "",
   "/// Text nested as deep as the reader allows is read, written, compared and dropped on a test's own stack.",
   "#[test]", "fn nesting_at_the_limit() {",
   "    let deep = |levels: usize| format!(\"{}{}\", \"[\".repeat(levels), \"]\".repeat(levels));",
   "    let read = json::parse(&deep(513)).expect(\"513 levels are read\");",
   "    assert_eq!(read.text(), deep(513));",
   "    let copy = read.clone();",
   "    assert!(copy == read);",
   "    let held = rt::Json::parse(&deep(513)).expect(\"513 levels are held\");",
   "    assert_eq!(held.text(), deep(513));",
   "    assert_eq!(held.to_json().text(), deep(513));",
   "    assert!(json::parse(&deep(514)).is_err());",
   "    assert!(json::parse(&deep(100_000)).is_err());",
   "    let keyed = format!(\"{}1{}\", \"{\\\"a\\\":\".repeat(512), \"}\".repeat(512));",
   "    assert_eq!(json::parse(&keyed).map(|j| j.text()), Ok(keyed.clone()));",
   "}"]) ++ "\n"

/-- Where the package holds the programs a judge runs. They are example targets, so no folder Cargo looks in for
tests or examples holds them. -/
def examplesProgramPath : String := "tests/judge/examples.rs"
def mutationProgramPath : String := "tests/judge/mutation.rs"

/-- `tests/judge/examples.rs`, without its header: each judged node's body, run on the node's examples, and what
holds its output to the node's ensures. -/
def examplesProgram (lib : String) (mods : List (String × String)) (judged : List (Flow × Node)) : M String := do
  let rows ← judged.mapM (fun (f, n) => do
    let inT ← tyName (inputHint n) n.inTy
    let outT ← tyName (outputHint n) (.union n.outW)
    pure ("\n".intercalate [s!"        ({rsString f.name}, {rsString n.name}, &|j| " ++ "{",
      s!"            let input = <{inT} as Wire>::from_json(j)?;",
      s!"            Ok(::{lib}::bodies::{ident (flowMod mods f.name)}::{ident (nodeName f n)}::body(&input).map_err(|fault| fault.to_string())?.map(|output| output.to_json()))",
      "        }, &|i, o| {",
      s!"            let input = <{inT} as Wire>::from_json(i)?;",
      s!"            let output = <{outT} as Wire>::from_json(o)?;",
      s!"            let (defaults, bodies) = (common::Defaults, ::{lib}::supplied::Bodies);",
      "            let cx = Context::new(&defaults, &bodies);",
      s!"            Ok(::{lib}::flows::{ident (flowMod mods f.name)}::{ensuresFn f n}(&input, &output, &cx).unwrap_or(true))",
      "        }),"]))
  pure (((examplesSource.replace "__LIB__" lib).replace "__COUNT__" (toString judged.length)).replace "__BODIES__" ("\n".intercalate rows))

/-- `tests/judge/mutation.rs`, without its header, which breaks only the files of `bodies`, each after its
node as `<flow>/<node>`. -/
def mutationProgram (bodies : List (String × String)) : String :=
  mutationSource.replace "__BODIES__" ("\n".intercalate (bodies.map (fun (key, p) => s!"    ({rsString key}, {rsString p}),")))

/-- What `Cargo.toml` says of a program a judge runs: an example target, which `cargo test` builds and never runs. -/
def exampleTable (name path : String) : List String :=
  ["", "[[example]]", s!"name = {rsString name}", s!"path = {rsString path}"]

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
    let cx := ["let defaults = common::Defaults;", s!"let bodies = ::{lib}::supplied::Bodies;", "let cx = Context::new(&defaults, &bodies);"]
    let keeps := if d.ensures.isNone then [] else [
      "for tried in part(case, \"keeps\").as_array().cloned().unwrap_or_default().iter() {",
      s!"    let out = <{resT} as Wire>::from_json(part(tried, \"out\"))?;",
      s!"    let holds = ::{lib}::provided::{contractFn d}({args}, &out, &cx).map_err(common::lacking)?;",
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
        s!"if !::{lib}::provided::{contractFn d}({args}, &result, &cx).map_err(common::lacking)? " ++ "{",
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
  let answered := fun (name : String) => ds.any (·.name == name) && (defaultOf name).isSome
  if answered "compress.deflate" && answered "compress.inflate" then tests := tests ++ [compressTest]
  if answered "regex.replace" then tests := tests ++ [regexTest]
  if answered "zone.to_instant" || answered "zone.to_local" then tests := tests ++ [zoneYearsTest (answered "zone.to_instant") (answered "zone.to_local")]
  let head := ["//! The provided interfaces: each contract, and each default the binding's directions give.", testAllowed, "", "mod common;", "",
    "use common::{each, part, same};"] ++ testUses lib
  pure ("\n\n".intercalate ((head :: tests).map (fun b => "\n".intercalate b)) ++ "\n")

/-- `tests/bodies.rs`, without its header: each body, held to its node's types and `ensures` on the node's fixture
inputs. A body that isn't written passes on its own fault only. -/
def bodiesTestModule (lib : String) (mods : List (String × String)) (flows : List Flow) : M String := do
  let mut tests : List (List String) := []
  let written := flows.flatMap (fun f => (f.nodes.filter isSupplied).map (fun n => (f, n)))
  let names := distinctBy "_" (written.map (fun (f, n) => s!"{flowMod mods f.name}_{nodeName f n}"))
  for (name, f, n) in names.zip written do
    let inT ← tyName (inputHint n) n.inTy
    let outT ← tyName (outputHint n) (.union n.outW)
    let flowPath := s!"::{lib}::flows::{ident (flowMod mods f.name)}"
    tests := tests ++ [fileTest name s!"The body of {n.name} in {f.name}, held to the node's types and its ensures." s!"{f.name}/nodes/{n.name}.json"
      ([s!"let input = <{inT} as Wire>::from_json(part(case, \"in\"))?;",
        s!"let output: {outT} = match ::{lib}::bodies::{ident (flowMod mods f.name)}::{ident (nodeName f n)}::body(&input) " ++ "{",
        "    Ok(Some(output)) => output,",
        "    Ok(None) => return Ok(()), // no answer",
        s!"    Err(Fault::NoBody " ++ "{ flow, node }" ++ s!") if flow == {rsString f.name} && node == {rsString n.name} => " ++ "{",
        "        // No body yet: the file is as flow emit made it. What answers for the node gives the same fault on.",
        s!"        return match ::{lib}::supplied::Bodies.{suppliedMethod flows f n}(&input) " ++ "{",
        s!"            Err(fault) if fault.to_string() == {rsString s!"{n.name} of {f.name} has no body yet"} => Ok(()),",
        "            other => Err(format!(\"the body has no body yet, and what answers for the node gives {:?}\", other)),",
        "        };",
        "    }",
        "    Err(fault) => return Err(fault.to_string()),",
        "};",
        "let written = output.to_json();",
        s!"let read = <{outT} as Wire>::from_json(&written)?;",
        "same(\"the output read and written again\", &read.to_json(), &written)?;",
        "let defaults = common::Defaults;", s!"let bodies = ::{lib}::supplied::Bodies;", "let cx = Context::new(&defaults, &bodies);",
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
