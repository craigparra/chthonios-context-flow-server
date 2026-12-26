// Made once by flow emit, and never written again. This file is yours: write the body of check-claim here.
//
// The effect node check-claim of check-item. It takes types::ClaimValue and gives types::CheckClaimOutput.
// Give `Ok(None)` when there is no answer: the run rests there, unanswered. Give a failure to stop the run.
// Until the body is written it gives the failure below, which says so.
//
// Directions, from the binding corpus-check-rust:
// - flow-bind-rs:no-unsafe: Write the body in safe Rust alone. It has no unsafe block, and it returns a failure where it can't answer and never panics.
// - flow-bind-rs:no-network: The body opens no network connection of any kind and looks up no host name. Whatever it needs from outside arrives in its input.
#![allow(unused_imports, unused_variables)]

use crate::rest::Fault;
use crate::{rt, types};

pub fn body(input: &types::ClaimValue) -> Result<Option<types::CheckClaimOutput>, Fault> {
    Err(Fault::NoBody { flow: "check-item", node: "check-claim" })
}
