// Made once by flow emit, and never written again. This file is yours: write the body of ask-inner here.
//
// The relation node ask-inner of ask-top. It takes types::AskInput and gives types::AskInnerOutput.
// Give `Ok(None)` when there is no answer: the run rests there, unanswered. Give a failure to stop the run.
// Until the body is written it gives the failure below, which says so.
#![allow(unused_imports, unused_variables)]

use crate::rest::Fault;
use crate::{rt, types};

pub fn body(input: &types::AskInput) -> Result<Option<types::AskInnerOutput>, Fault> {
    Err(Fault::NoBody { flow: "ask-top", node: "ask-inner" })
}
