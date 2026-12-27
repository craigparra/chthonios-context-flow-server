//! Runs each judged body on its examples: for this input, exactly this output.
//!
//! The last line it prints is {"passed", "of", "failed"}, for a judge. It exits 0 when every example passes. What a
//! hidden example asks for is never printed. It is an example target of the package, so `cargo test` builds it and
//! never runs it: a body that isn't written fails here, and not there.
#![allow(dead_code, unused_imports, unused_variables)]

use ::__LIB__::rt::Wire;
use ::__LIB__::{json, rt, types};

/// A body as it is run here: given an input as JSON, its answer as the codec writes it, or none where it has no
/// answer, or why it stopped.
type Run<'a> = &'a dyn Fn(&json::Value) -> Result<Option<json::Value>, String>;

static NULL: json::Value = json::Value::Null;

fn part<'a>(j: &'a json::Value, name: &str) -> &'a json::Value {
    j.get(name).unwrap_or(&NULL)
}

/// The examples of a node, as the package holds them.
fn examples(flow: &str, node: &str) -> Result<Vec<json::Value>, String> {
    let path = format!("{}/tests/fixtures/examples/{}/{}.json", env!("CARGO_MANIFEST_DIR"), flow, node);
    let text = std::fs::read_to_string(&path).map_err(|why| format!("{}: {}", path, why))?;
    let file = json::parse(&text).map_err(|why| format!("{}: {}", path, why))?;
    match part(&file, "examples").as_array() {
        Some(found) if !found.is_empty() => Ok(found.clone()),
        _ => Err(format!("{}: it holds no example", path)),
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

fn main() {
    // A judged node, by its flow and its name, with its body.
    let bodies: [(&str, &str, Run); __COUNT__] = [
__BODIES__
    ];
    // A panic is reported below, for an example that is shown, and nowhere else.
    std::panic::set_hook(Box::new(|_| {}));
    let mut passed = 0usize;
    let mut failed: Vec<String> = Vec::new();
    let mut notes: Vec<String> = Vec::new();
    for (flow, node, run) in bodies {
        let found = match examples(flow, node) {
            Ok(found) => found,
            Err(why) => {
                // Without the examples there is no result to give, and a judge reads that as an error.
                eprintln!("{}", why);
                std::process::exit(2);
            }
        };
        for example in found.iter() {
            let name = format!("{}/{}/{}", flow, node, part(example, "name").as_str().unwrap_or("?"));
            let want = part(example, "out").text();
            let why = match given(run, part(example, "in")) {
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
    for note in notes.iter() {
        eprintln!("{}", note);
    }
    let names: Vec<String> = failed.iter().map(|name| json::Value::str(name).text()).collect();
    println!("{{\"passed\": {}, \"of\": {}, \"failed\": [{}]}}", passed, passed + failed.len(), names.join(", "));
    std::process::exit(if failed.is_empty() { 0 } else { 1 });
}
