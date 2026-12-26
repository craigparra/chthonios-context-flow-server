// Made once by flow emit, and never written again. This file is yours: write the body of ask here.
//
// The effect node ask of ask-inner. It takes types::AskInput and gives types::AskOutput.
// Give `Ok(None)` when there is no answer: the run rests there, unanswered. Give a failure to stop the run.
// Until the body is written it gives the failure below, which says so.
#![allow(unused_imports, unused_variables)]

use crate::rest::Fault;
use crate::{rt, types};

pub fn body(input: &types::AskInput) -> Result<Option<types::AskOutput>, Fault> {
    Err(Fault::NoBody { flow: "ask-inner", node: "ask" })
}
