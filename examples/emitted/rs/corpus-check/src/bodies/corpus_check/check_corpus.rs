// Made once by flow emit, and never written again. This file is yours: write the body of check-corpus here.
//
// The effect node check-corpus of corpus-check. It takes types::CheckCorpusInput and gives types::CheckCorpusOutput.
// Give `None` when there is no answer: the run rests there, unanswered.
//
// Directions, from the binding corpus-check-rust:
// - flow-bind-rs:no-unsafe: Write the body in safe Rust alone. It has no unsafe block, and it returns a failure where it can't answer and never panics.
#![allow(unused_imports, unused_variables)]

use crate::{rt, types};

pub fn body(input: &types::CheckCorpusInput) -> Option<types::CheckCorpusOutput> {
    None
}
