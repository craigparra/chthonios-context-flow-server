// A body for check-claim of check-item, written by hand to try the judge with. It passes every example in
// examples/examples/check-claim.json. The rule is made up: a claim's number, divided by three, decides its verdict.
#![allow(unused_imports, unused_variables)]

use crate::rest::Fault;
use crate::{rt, types};

pub fn body(input: &types::ClaimValue) -> Result<Option<types::CheckClaimOutput>, Fault> {
    if input.id.is_empty() {
        return Ok(Some(refused("no claim id".to_string())));
    }
    let number = match input.id.strip_prefix("claim-") {
        Some(number) => number,
        None => return Ok(Some(refused(format!("not a claim: {}", input.id)))),
    };
    if number.is_empty() || !number.bytes().all(|digit| digit.is_ascii_digit()) {
        return Ok(None);
    }
    // A number may be longer than any integer type holds, so its remainder is taken a digit at a time.
    let rest = number.bytes().fold(0u32, |rest, digit| (rest * 10 + u32::from(digit - b'0')) % 3);
    let verdict = if rest == 1 {
        types::Verdict::Passed
    } else if rest == 2 {
        types::Verdict::Failed
    } else {
        types::Verdict::Unsure
    };
    Ok(Some(types::CheckClaimOutput::Judged(types::JudgedValue { verdict })))
}

fn refused(reason: String) -> types::CheckClaimOutput {
    types::CheckClaimOutput::Failed(types::FailedValue { reason })
}
