impl Held {
    /// The value as JSON, as the flow language writes it.
    pub fn to_json(&self) -> json::Value {
        match self {
HELD_ARMS
        }
    }
}

/// How a run rested.
#[derive(Clone, Debug, PartialEq)]
pub enum Rest {
    /// A node gave a case that ends the run. `value` is what the case carries, when it carries anything.
    Ended { flow: &'static str, node: &'static str, case: &'static str, value: Option<Held> },
    /// The run reached a handoff node, with the input it would be given.
    HandedOff { flow: &'static str, node: &'static str, input: Held },
    /// A node gave an output that not exactly one edge takes. `matching` names those that do.
    NoEdge { flow: &'static str, node: &'static str, output: Held, matching: Vec<&'static str> },
    /// A node that gathers is waiting for what it gathers.
    Waiting { flow: &'static str, node: &'static str },
    /// An effect or relation node had no answer for its input.
    Unanswered { flow: &'static str, node: &'static str, input: Held },
    /// A provided interface had no answer for its arguments, which are given with each parameter's name.
    UnansweredCall { flow: &'static str, node: &'static str, interface: &'static str, arguments: Vec<(&'static str, Held)> },
}

impl Rest {
    /// The rest as `flow run` prints it.
    pub fn to_json(&self) -> json::Value {
        let text = |s: &str| json::Value::str(s);
        match self {
            Rest::Ended { node, case, value, .. } => {
                let mut fields = vec![("ended", text(node)), ("case", text(case))];
                if let Some(value) = value {
                    fields.push(("value", value.to_json()));
                }
                json::object(fields)
            }
            Rest::HandedOff { node, input, .. } => json::object(vec![("handedOff", text(node)), ("input", input.to_json())]),
            Rest::NoEdge { node, output, matching, .. } => json::object(vec![
                ("noEdge", text(node)),
                ("matching", json::Value::Arr(matching.iter().map(|edge| text(edge)).collect())),
                ("output", output.to_json()),
            ]),
            Rest::Waiting { node, .. } => json::object(vec![("waiting", text(node))]),
            Rest::Unanswered { node, input, .. } => json::object(vec![("unanswered", text(node)), ("input", input.to_json())]),
            Rest::UnansweredCall { node, interface, arguments, .. } => json::object(vec![
                ("unanswered", text(interface)),
                ("node", text(node)),
                ("in", json::object(arguments.iter().map(|(name, value)| (*name, value.to_json())).collect())),
            ]),
        }
    }
}

/// A provided interface had no answer: its name, and the arguments it was asked with.
#[derive(Clone, Debug, PartialEq)]
pub struct NoAnswer {
    pub interface: &'static str,
    pub arguments: Vec<(&'static str, Held)>,
}

impl NoAnswer {
    /// The rest of a run that asked at this node.
    pub fn at(self, flow: &'static str, node: &'static str) -> Rest {
        Rest::UnansweredCall { flow, node, interface: self.interface, arguments: self.arguments }
    }
}

/// Why a run stopped without resting.
#[derive(Clone, Debug, PartialEq)]
pub enum Fault {
    /// An effect or relation node was given an output that breaks what the node promises.
    ContractBroken { flow: &'static str, node: &'static str },
    /// An effect or relation node was reached, and its body file is as `flow emit` made it.
    NoBody { flow: &'static str, node: &'static str },
}

impl std::fmt::Display for Fault {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Fault::ContractBroken { flow, node } => write!(f, "the output given for {} of {} breaks what the node promises", node, flow),
            Fault::NoBody { flow, node } => write!(f, "{} of {} has no body yet", node, flow),
        }
    }
}

impl std::error::Error for Fault {}

/// What a run is given: what answers the provided interfaces, and what answers for the effect and relation nodes.
#[derive(Clone, Copy)]
pub struct Context<'a> {
    pub provided: &'a dyn Provided,
    pub supplied: &'a dyn Supplied,
}

impl<'a> Context<'a> {
    pub fn new(provided: &'a dyn Provided, supplied: &'a dyn Supplied) -> Context<'a> {
        Context { provided, supplied }
    }

    /// The body files answer for the effect and relation nodes.
    pub fn with(provided: &'a dyn Provided) -> Context<'a> {
        Context { provided, supplied: &Bodies }
    }
}
