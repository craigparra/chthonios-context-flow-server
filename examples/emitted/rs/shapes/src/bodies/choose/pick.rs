// Made once by flow emit, and never written again. This file is yours: write the body of pick here.
//
// The relation node pick of choose. It takes types::CountInput and gives types::PickOutput.
// Give `Ok(None)` when there is no answer: the run rests there, unanswered. Give a failure to stop the run.
// Until the body is written it gives the failure below, which says so.
//
// Directions, from the binding shapes-rust:
// - flow-bind-example:awkward-text: Text that is hard to carry: a "quote", a \ backslash, three quotes """ in a row, a second line,      , and a tab.
#![allow(unused_imports, unused_variables)]

use crate::rest::Fault;
use crate::{rt, types};

pub fn body(input: &types::CountInput) -> Result<Option<types::PickOutput>, Fault> {
    Err(Fault::NoBody { flow: "choose", node: "pick" })
}
