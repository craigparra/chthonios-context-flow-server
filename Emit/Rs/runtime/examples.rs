//! Runs each judged body on its examples: for this input, exactly this output.
//!
//! Then, when every example passes, it runs each body on the inputs of its node's own fixtures, and holds what it gives
//! to the node's types and its ensures. A body that isn't written for one of them fails here, where the generated
//! tests skip it.
//!
//! The last line it prints is {"passed", "of", "failed", "contract", "notes"}, for a judge: `failed` names the
//! examples, and `contract` the fixtures' inputs. It exits 0 when neither names any. An example no body may satisfy is
//! {"error"}, and exits 2. What a hidden example asks for is never printed. Given `examples`, it runs the examples
//! alone, and its line ends at `failed`. With FLOW_JUDGE_ONLY, a judged node as <flow>/<node>, everything here is of
//! that node alone. It is an example target of the package, so `cargo test` builds it and
//! never runs it: a body that isn't written fails here, and not there.
#![allow(dead_code, unused_imports, unused_variables)]

#[path = "../common/mod.rs"]
mod common;

use ::__LIB__::rest::{Context, NoAnswer};
use ::__LIB__::rt::Wire;
use ::__LIB__::{json, rt, types};

/// A body as it is run here: given an input as JSON, its answer as the codec writes it, or none where it has no
/// answer, or why it stopped.
type Run<'a> = &'a dyn Fn(&json::Value) -> Result<Option<json::Value>, String>;

/// Whether an output, for an input, keeps the node's ensures, or why either can't be read. An interface with no
/// answer here can't say no.
type Keeps<'a> = &'a dyn Fn(&json::Value, &json::Value) -> Result<bool, String>;

static NULL: json::Value = json::Value::Null;

fn part<'a>(j: &'a json::Value, name: &str) -> &'a json::Value {
    j.get(name).unwrap_or(&NULL)
}

/// A list a fixture holds. Without it there is no result to give, and a judge reads that as an error.
fn listed(path: &str, name: &str) -> Vec<json::Value> {
    match read(path, name) {
        Ok(found) => found,
        Err(why) => {
            eprintln!("{}", why);
            std::process::exit(2);
        }
    }
}

fn read(path: &str, name: &str) -> Result<Vec<json::Value>, String> {
    let path = format!("{}/tests/fixtures/{}", env!("CARGO_MANIFEST_DIR"), path);
    let text = std::fs::read_to_string(&path).map_err(|why| format!("{}: {}", path, why))?;
    let file = json::parse(&text).map_err(|why| format!("{}: {}", path, why))?;
    match part(&file, name).as_array() {
        Some(found) if !found.is_empty() || name != "examples" => Ok(found.clone()),
        _ => Err(format!("{}: it holds no {}", path, name)),
    }
}

/// What a body gives for one example's input, as the text the codec writes. A body that panics has stopped, and the
/// examples after it still run.
fn given(run: Run, input: &json::Value) -> Result<String, String> {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(input))) {
        Ok(Ok(Some(output))) => Ok(output.text()),
        Ok(Ok(None)) => Ok(NULL.text()),
        Ok(Err(why)) => Err(why),
        Err(payload) => {
            let said = payload.downcast_ref::<&str>().map(|s| s.to_string()).or_else(|| payload.downcast_ref::<String>().cloned());
            Err(format!("the body panicked: {}", said.unwrap_or_else(|| "it didn't say why".to_string())))
        }
    }
}

fn quoted(names: &[String]) -> String {
    names.iter().map(|name| json::Value::str(name).text()).collect::<Vec<String>>().join(", ")
}

fn main() {
    // A judged node, by its flow and its name, with its body and what holds an output to its contract.
    let bodies: [(&str, &str, Run, Keeps); __COUNT__] = [
__BODIES__
    ];
    let only = std::env::var("FLOW_JUDGE_ONLY").unwrap_or_default();
    let bodies: Vec<_> = bodies.into_iter().filter(|(flow, node, _, _)| only.is_empty() || format!("{}/{}", flow, node) == only).collect();
    if bodies.is_empty() {
        println!("\n{{\"error\": {}}}", json::Value::str(&format!("{} is no node of this package that has examples", only)).text());
        std::process::exit(2);
    }
    // A panic is reported below, for an example that is shown, and nowhere else.
    std::panic::set_hook(Box::new(|_| {}));
    let mut passed = 0usize;
    let mut failed: Vec<String> = Vec::new();
    let mut notes: Vec<String> = Vec::new();
    let alone = std::env::args().nth(1).as_deref() == Some("examples");
    for (flow, node, _, keeps) in bodies.iter().filter(|_| !alone) {
        for example in listed(&format!("examples/{}/{}.json", flow, node), "examples").iter() {
            let out = part(example, "out");
            if !matches!(out, json::Value::Null) && keeps(part(example, "in"), out) == Ok(false) {
                let why = format!("the example {}/{}/{} asks for an output that breaks what {} ensures, so no body may give it", flow, node,
                    part(example, "name").as_str().unwrap_or("?"), node);
                println!("\n{{\"error\": {}}}", json::Value::str(&why).text());
                std::process::exit(2);
            }
        }
    }
    for (flow, node, run, _) in bodies.iter() {
        for example in listed(&format!("examples/{}/{}.json", flow, node), "examples").iter() {
            let name = format!("{}/{}/{}", flow, node, part(example, "name").as_str().unwrap_or("?"));
            let want = part(example, "out").text();
            let why = match given(*run, part(example, "in")) {
                Ok(got) if got == want => None,
                Ok(got) => Some(format!("it gave {}, not {}", got, want)),
                Err(why) => Some(why),
            };
            match why {
                None => passed += 1,
                Some(why) => {
                    let shown = matches!(part(example, "shown"), json::Value::Bool(true));
                    notes.push(if shown { format!("{}: {}", name, why) } else { format!("{}: failed", name) });
                    failed.push(name);
                }
            }
        }
    }
    let mut contract: Vec<String> = Vec::new();
    for (flow, node, run, keeps) in bodies.iter().filter(|_| !alone && failed.is_empty()) {
        for case in listed(&format!("{}/nodes/{}.json", flow, node), "cases").iter() {
            let input = part(case, "in");
            let why = match given(*run, input) {
                Ok(got) if got == NULL.text() => None,
                Ok(got) => match json::parse(&got).map_err(|why| why.to_string()).and_then(|output| keeps(input, &output)) {
                    Ok(true) => None,
                    Ok(false) => Some(format!("it gave {}, which breaks what {} ensures", got, node)),
                    Err(why) => Some(why),
                },
                Err(why) => Some(why),
            };
            if let Some(why) = why {
                let name = format!("{}/{}/{}", flow, node, part(case, "name").as_str().unwrap_or("?"));
                notes.push(format!("{}, an input of the generated tests: {}", name, why));
                contract.push(name);
            }
        }
    }
    for note in notes.iter() {
        eprintln!("{}", note);
    }
    // A body may have printed a line it didn't end.
    print!("\n{{\"passed\": {}, \"of\": {}, \"failed\": [{}]", passed, passed + failed.len(), quoted(&failed));
    if !alone {
        print!(", \"contract\": [{}], \"notes\": [{}]", quoted(&contract), quoted(&notes));
    }
    println!("}}");
    std::process::exit(if failed.is_empty() && contract.is_empty() { 0 } else { 1 });
}
