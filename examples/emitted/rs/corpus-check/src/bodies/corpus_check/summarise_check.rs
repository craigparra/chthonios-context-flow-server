// Made once by flow emit, and never written again. This file is yours: write the body of summarise-check here.
//
// The effect node summarise-check of corpus-check. It takes types::SummariseValue and gives types::SummariseCheckOutput.
// Give `None` when there is no answer: the run rests there, unanswered.
//
// Directions, from the binding corpus-check-rust:
// - flow-bind-rs:no-unsafe: Write the body in safe Rust alone. It has no unsafe block, and it returns a failure where it can't answer and never panics.
// - flow-bind-rs:idempotent: Running the body twice with one input leaves the world as running it once does, and gives the same output both times.
#![allow(unused_imports, unused_variables)]

use crate::{rt, types};

pub fn body(input: &types::SummariseValue) -> Option<types::SummariseCheckOutput> {
    None
}
