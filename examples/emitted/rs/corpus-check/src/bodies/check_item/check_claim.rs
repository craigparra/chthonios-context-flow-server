// Made once by flow emit, and never written again. This file is yours: write the body of check-claim here.
//
// The effect node check-claim of check-item. It takes types::ClaimValue and gives types::CheckClaimOutput.
// Give `None` when there is no answer: the run rests there, unanswered.
//
// Directions, from the binding corpus-check-rust:
// - flow-bind-rs:no-unsafe: Write the body in safe Rust alone. It has no unsafe block, and it returns a failure where it can't answer and never panics.
// - flow-bind-rs:no-network: The body opens no network connection of any kind and looks up no host name. Whatever it needs from outside arrives in its input.
#![allow(unused_imports, unused_variables)]

use crate::{rt, types};

pub fn body(input: &types::ClaimValue) -> Option<types::CheckClaimOutput> {
    None
}
