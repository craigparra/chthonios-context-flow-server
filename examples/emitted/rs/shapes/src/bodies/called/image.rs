// Made once by flow emit, and never written again. This file is yours: write the body of image here.
//
// The relation node image of called. It takes types::ImageInput and gives types::ImageOutput.
// Give `Ok(None)` when there is no answer: the run rests there, unanswered. Give a failure to stop the run.
// Until the body is written it gives the failure below, which says so.
#![allow(unused_imports, unused_variables)]

use crate::rest::Fault;
use crate::{rt, types};

pub fn body(input: &types::ImageInput) -> Result<Option<types::ImageOutput>, Fault> {
    Err(Fault::NoBody { flow: "called", node: "image" })
}
