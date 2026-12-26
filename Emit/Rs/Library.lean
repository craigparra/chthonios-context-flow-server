import Emit.Rs.Provided
/-!
The provided interfaces in Rust: the answer each direction of `flow-bind-rs` gives for each of the standard set it
can answer.

Lean doesn't know what an interface answers, so no fixture tests a default. `tests/provided.rs` holds each to its
interface's type and contract, and `hash.sha256` to digests Lean computes. `RESULT` in a line stands for the type of
the interface's result, without its `Option`.
-/
namespace Emit.Rs

/-- A regular expression the crate `regex` can't read has no answer. -/
def regexDefault (answer : String) : Default :=
  { crates := ["regex"], uses := "the crate regex",
    source := ["match regex::Regex::new(pattern) {", s!"    Ok(found) => Some({answer}),",
      "    // A pattern the crate can't read, or one too large for it, has no answer.", "    Err(_) => None,", "}"] }

/-- Rust's `f64` is IEEE 754's 64-bit float, and its arithmetic rounds to nearest, ties to even. -/
def floatDefault (source : List String) : Default := { source, uses := "f64" }

/-- Why a year of 2100 or later has no answer. 47,482 is the day 2100-01-01, counted from 1970. -/
def zoneEnd : List String :=
  ["// The crate's rules for a zone end with the year 2099, and past them it leaves daylight time out. So a local time",
   "// or an instant of 2100 or later has no answer here, where a wrong one would be given."]

/-- The zone of the IANA database that `zone` names, or no instant and no local time for a name it doesn't have. -/
def zoneLines : List String :=
  ["use chrono::{Offset, TimeZone};",
   "let found: chrono_tz::Tz = match zone.parse() {", "    Ok(found) => found,", "    Err(_) => return Some(None),", "};"]

/-- `zone.to_instant`. Where a zone's clocks go back, a local time comes twice: the crate gives both instants, and the
direction says which the package gives. -/
def zoneInstantDefault (later : Bool) : Default :=
  { crates := ["chrono", "chrono-tz"], uses := "the crate chrono-tz",
    source := [
      s!"// Where a zone's clocks go back, a local time comes twice, and this gives the {if later then "later" else "earlier"}. Where they go forward,",
      "// a local time is skipped, and this gives none, as it does for a zone the crate's data doesn't have."]
      ++ zoneEnd ++ ["if date.days() >= 47_482 {", "    return None;", "}"] ++ zoneLines ++ [
      "let seconds = date.days() as i128 * 86_400 + (time.nanos() / 1_000_000_000) as i128;",
      "let wall = match i64::try_from(seconds).ok().and_then(|s| chrono::DateTime::from_timestamp(s, 0)) {",
      "    Some(moment) => moment.naive_utc(),", "    None => return Some(None),", "};",
      "let offset = match found.offset_from_local_datetime(&wall) {",
      "    chrono::LocalResult::Single(only) => only,",
      s!"    chrono::LocalResult::Ambiguous(earlier, later) => {if later then "later" else "earlier"},",
      "    chrono::LocalResult::None => return Some(None),", "};",
      "let ahead = offset.fix().local_minus_utc() as i128;",
      "let day = date.days() as i128 * 86_400_000_000_000;",
      "let at = day - ahead * 1_000_000_000 + time.nanos() as i128;",
      "if at >= 47_482 * 86_400_000_000_000 {", "    return None;", "}",
      "Some(rt::Instant::of_nanos(at))"] }

def zoneLocalDefault : Default :=
  { crates := ["chrono", "chrono-tz"], uses := "the crate chrono-tz",
    source := ["// A zone the crate's data doesn't have, and a local day before year 1, give none."] ++ zoneEnd
      ++ ["if at.nanos() >= 47_482 * 86_400_000_000_000 {", "    return None;", "}"] ++ zoneLines ++ [
      "let seconds = at.nanos().div_euclid(1_000_000_000);",
      "let moment = match i64::try_from(seconds).ok().and_then(|s| chrono::DateTime::from_timestamp(s, 0)) {",
      "    Some(moment) => moment.naive_utc(),", "    None => return Some(None),", "};",
      "let ahead = found.offset_from_utc_datetime(&moment).fix().local_minus_utc() as i128;",
      "let local = at.nanos() + ahead * 1_000_000_000;",
      "if local >= 47_482 * 86_400_000_000_000 {", "    return None;", "}",
      "let days = i64::try_from(local.div_euclid(86_400_000_000_000)).ok().and_then(rt::Date::of_days);",
      "let nanos = i64::try_from(local.rem_euclid(86_400_000_000_000)).ok().and_then(rt::Time::of_nanos);",
      "match (days, nanos) {", "    (Some(date), Some(time)) => Some(Some(RESULT { date, time })),", "    _ => Some(None),", "}"] }

/-- Raw DEFLATE both ways with the crate `flate2`. The output grows until the stream ends. -/
def flateDefault (deflate : Bool) : Default :=
  { crates := ["flate2"], uses := "the crate flate2",
    source := if deflate then [
      "// Raw DEFLATE, RFC 1951, with no header.",
      "let mut squeezer = flate2::Compress::new(flate2::Compression::best(), false);",
      "let mut found: Vec<u8> = Vec::with_capacity(data.0.len() / 2 + 64);",
      "loop {",
      "    let taken = usize::try_from(squeezer.total_in()).unwrap_or(usize::MAX);",
      "    let left: &[u8] = data.0.get(taken..).unwrap_or(&[]);",
      "    match squeezer.compress_vec(left, &mut found, flate2::FlushCompress::Finish) {",
      "        Ok(flate2::Status::StreamEnd) => return Some(rt::Bytes(found)),",
      "        Ok(_) => found.reserve(found.capacity().max(64)),",
      "        Err(_) => return None,",
      "    }",
      "}"]
    else [
      "// Raw DEFLATE, RFC 1951. None for bytes that aren't one whole stream of it.",
      "let mut puffer = flate2::Decompress::new(false);",
      "let mut found: Vec<u8> = Vec::with_capacity(data.0.len().saturating_mul(4).max(64));",
      "loop {",
      "    let (read, written) = (puffer.total_in(), puffer.total_out());",
      "    if found.len() == found.capacity() {",
      "        found.reserve(found.capacity().max(64));",
      "    }",
      "    let taken = usize::try_from(read).unwrap_or(usize::MAX);",
      "    let left: &[u8] = data.0.get(taken..).unwrap_or(&[]);",
      "    match puffer.decompress_vec(left, &mut found, flate2::FlushDecompress::None) {",
      "        Ok(flate2::Status::StreamEnd) => {",
      "            let whole = usize::try_from(puffer.total_in()).ok() == Some(data.0.len());",
      "            return Some(if whole { Some(rt::Bytes(found)) } else { None });",
      "        }",
      "        // Something was read or written: go on. Nothing was: the stream ends before it is whole.",
      "        Ok(_) if puffer.total_in() > read || puffer.total_out() > written => {}",
      "        _ => return Some(None),",
      "    }",
      "}"] }

/-- The answer a direction gives an interface of the standard set, or none: where the direction doesn't answer it. -/
def libraryDefault (term interface : String) : Option Default :=
  if !answersWith interface term then none
  else match interface with
  | "regex.matches" => some (regexDefault "found.is_match(text)")
  | "regex.replace" => some (regexDefault "found.replace_all(text, replacement.as_str()).into_owned()")
  | "float.add" => some (floatDefault ["Some(rt::Float64::of(a.value() + b.value()))"])
  | "float.sub" => some (floatDefault ["Some(rt::Float64::of(a.value() - b.value()))"])
  | "float.mul" => some (floatDefault ["Some(rt::Float64::of(a.value() * b.value()))"])
  | "float.div" => some (floatDefault ["// IEEE 754: a number over zero is an infinity, and zero over zero is NaN.",
      "Some(rt::Float64::of(a.value() / b.value()))"])
  | "float.sqrt" => some (floatDefault ["// IEEE 754: the root of a negative number is NaN, and the root of -0.0 is -0.0.",
      "Some(rt::Float64::of(x.value().sqrt()))"])
  | "float.of_decimal" => some (floatDefault ["// The nearest float, ties to even. One past the greatest is an infinity.",
      "Some(rt::Float64::of_decimal(d))"])
  | "float.to_decimal" => some (floatDefault ["// The float's exact value, rounded at the scale. None for NaN and the infinities.",
      "Some(x.to_decimal(scale, *mode))"])
  | "hash.sha256" => some {
      source := ["use sha2::Digest;", "Some(rt::Bytes(sha2::Sha256::digest(&data.0).to_vec()))"],
      crates := ["sha2"], uses := "the crate sha2" }
  | "zone.to_local" => some zoneLocalDefault
  | "zone.to_instant" => some (zoneInstantDefault (term == "flow-bind-rs:chrono-tz-later-instant"))
  | "compress.deflate" => some (flateDefault true)
  | "compress.inflate" => some (flateDefault false)
  | _ => none

end Emit.Rs
