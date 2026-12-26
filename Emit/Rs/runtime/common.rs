/// A fixture file, read with the package's own JSON.
pub fn fixture(path: &str) -> json::Value {
    let full = format!("{}/tests/fixtures/{}", env!("CARGO_MANIFEST_DIR"), path);
    let text = std::fs::read_to_string(&full).unwrap_or_else(|e| panic!("{}: {}", full, e));
    json::parse(&text).unwrap_or_else(|e| panic!("{}: {}", full, e))
}

static NULL: json::Value = json::Value::Null;

/// A part of a case, or null where the case doesn't have it.
pub fn part<'a>(case: &'a json::Value, name: &str) -> &'a json::Value {
    case.get(name).unwrap_or(&NULL)
}

/// Two JSON values are the same when they are written as the same text.
pub fn same(what: &str, got: &json::Value, want: &json::Value) -> Result<(), String> {
    if got.text() == want.text() {
        Ok(())
    } else {
        Err(format!("{}: got {}, expected {}", what, got.text(), want.text()))
    }
}

/// Runs `check` on every case of a fixture file, and fails with the name of each case it fails for.
pub fn each(path: &str, check: &dyn Fn(&json::Value, &json::Value) -> Result<(), String>) {
    let file = fixture(path);
    let cases = part(&file, "cases").as_array().cloned().unwrap_or_default();
    let mut failed = Vec::new();
    for case in cases.iter() {
        if let Err(why) = check(&file, case) {
            failed.push(format!("{}, case {}: {}", path, part(case, "name").as_str().unwrap_or("?"), why));
        }
    }
    assert!(failed.is_empty(), "\n{}\n", failed.join("\n"));
}

/// What a test says when a call has no answer.
pub fn lacking(lack: NoAnswer) -> String {
    format!("no answer for {}", lack.interface)
}

/// A `Provided` that answers what a fixture holds, and has no answer for anything else.
pub struct Answers {
    pub table: json::Value,
}

impl Answers {
    /// The answers a case is computed with: its own, or else its file's.
    pub fn of(file: &json::Value, case: &json::Value) -> Answers {
        Answers { table: case.get("provided").unwrap_or(part(file, "provided")).clone() }
    }

    fn answer(&self, interface: &str, arguments: &[(&str, json::Value)]) -> Option<&json::Value> {
        for answer in self.table.get(interface)?.as_array()? {
            let given = part(answer, "in");
            if arguments.iter().all(|(name, value)| given.get(name).map(|g| g.text()) == Some(value.text())) {
                return answer.get("out");
            }
        }
        None
    }
}

/// A `Supplied` that answers what a fixture holds for each node, and has no answer for anything else.
pub struct Given {
    pub answers: json::Value,
}

impl Given {
    pub fn of(case: &json::Value) -> Given {
        Given { answers: part(case, "answers").clone() }
    }

    fn answer<I: Wire + PartialEq, O: Wire>(&self, flow: &str, node: &str, input: &I) -> Option<O> {
        for answer in self.answers.get(flow)?.get(node)?.as_array()? {
            if I::from_json(part(answer, "in")).ok().as_ref() == Some(input) {
                return O::from_json(part(answer, "out")).ok();
            }
        }
        None
    }
}

/// A whole run, held to how Lean's evaluator says it rests.
pub fn check_run<I: Wire>(file: &json::Value, case: &json::Value, entry: &dyn Fn(&I, &Context) -> Result<Rest, Fault>) -> Result<(), String> {
    let answers = Answers::of(file, case);
    let given = Given::of(case);
    let cx = Context::new(&answers, &given);
    let input = I::from_json(part(case, "in"))?;
    let broken = part(case, "broken");
    if let (Some(flow), Some(node)) = (part(broken, "flow").as_str(), part(broken, "node").as_str()) {
        return match entry(&input, &cx) {
            Err(Fault::ContractBroken { flow: at_flow, node: at_node }) if at_flow == flow && at_node == node => Ok(()),
            other => Err(format!("expected a broken contract at {} of {}, got {:?}", node, flow, other)),
        };
    }
    let rest = entry(&input, &cx).map_err(|fault| fault.to_string())?;
    same("how the run rests", &rest.to_json(), part(case, "rest"))
}
