//! Breaks each judged body in small ways, one at a time, and runs the examples on each.
//!
//! A break that every example still passes is a survivor: the examples don't tell that body from the right one. It
//! works in a copy of the package, which it builds apart and removes, breaks only the files listed below, and uses the
//! standard library alone. The last line it prints is {"breaks", "survivors"}, for a judge. A break that doesn't
//! compile or doesn't finish is counted, and hasn't survived. It reads a body as tokens and not as Rust, so some of
//! its breaks don't compile.
#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// Each node that has examples, as <flow>/<node>, and its body file. Nothing else is broken.
const BODIES: &[(&str, &str)] = &[
__BODIES__
];
/// How long the examples may take on one break, and how long building it may.
const SECONDS: u64 = 30;
const BUILD_SECONDS: u64 = 600;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Word,
    Int,
    Number,
    Text,
    Char,
    Lifetime,
    Sign,
}

/// A token of a body's source: where it is, its line, and whether white space is on both sides of it.
#[derive(Clone, Copy, Debug)]
struct Token {
    kind: Kind,
    start: usize,
    end: usize,
    line: usize,
    spaced: bool,
}

const SIGNS: [&str; 24] = ["<<=", ">>=", "...", "..=", "==", "!=", "<=", ">=", "&&", "||", "->", "=>", "::", "..", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=", "<<", ">>"];
const SUFFIXES: [&str; 12] = ["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];
/// Words after which a sign begins an expression, and doesn't join two.
const NOT_VALUES: [&str; 17] = ["return", "if", "else", "match", "in", "let", "mut", "while", "for", "as", "move", "break", "continue", "ref", "loop", "where", "fn"];

fn word_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_' || byte >= 0x80
}

/// The tokens of a source, without its comments. Text that ends early ends the last token.
fn tokens(source: &str) -> Vec<Token> {
    let bytes = source.as_bytes();
    let at = |i: usize| bytes.get(i).copied().unwrap_or(0);
    let mut found: Vec<Token> = Vec::new();
    let (mut i, mut line) = (0usize, 1usize);
    while i < bytes.len() {
        let byte = at(i);
        if byte == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if byte.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if byte == b'/' && at(i + 1) == b'/' {
            while i < bytes.len() && at(i) != b'\n' {
                i += 1;
            }
            continue;
        }
        if byte == b'/' && at(i + 1) == b'*' {
            let mut depth = 0usize;
            while i < bytes.len() {
                if at(i) == b'/' && at(i + 1) == b'*' {
                    depth += 1;
                    i += 2;
                } else if at(i) == b'*' && at(i + 1) == b'/' {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    if at(i) == b'\n' {
                        line += 1;
                    }
                    i += 1;
                }
            }
            continue;
        }
        let (start, began) = (i, line);
        // Text: "…", b"…", r"…", r#"…"#, br#"…"#.
        let mut quote = i;
        if at(quote) == b'b' {
            quote += 1;
        }
        let raw = at(quote) == b'r';
        if raw {
            quote += 1;
        }
        let mut hashes = 0usize;
        while raw && at(quote) == b'#' {
            hashes += 1;
            quote += 1;
        }
        let kind = if at(quote) == b'"' {
            i = quote + 1;
            loop {
                if i >= bytes.len() {
                    break;
                }
                if at(i) == b'\n' {
                    line += 1;
                }
                if !raw && at(i) == b'\\' {
                    if at(i + 1) == b'\n' {
                        line += 1;
                    }
                    i += 2;
                    continue;
                }
                if at(i) == b'"' && (0..hashes).all(|k| at(i + 1 + k) == b'#') {
                    i += 1 + hashes;
                    break;
                }
                i += 1;
            }
            Kind::Text
        } else if byte == b'\'' || (byte == b'b' && at(i + 1) == b'\'') {
            // A character, or a lifetime.
            let open = if byte == b'b' { i + 1 } else { i };
            if at(open + 1) == b'\\' {
                i = open + 1;
                while i < bytes.len() && at(i) != b'\'' && at(i) != b'\n' {
                    i += if at(i) == b'\\' { 2 } else { 1 };
                }
                i += 1;
                Kind::Char
            } else {
                let mut close = open + 2;
                while close < bytes.len() && (at(close) & 0xC0) == 0x80 {
                    close += 1;
                }
                if at(close) == b'\'' && at(open + 1) != b'\'' {
                    i = close + 1;
                    Kind::Char
                } else {
                    i = open + 1;
                    while i < bytes.len() && word_byte(at(i)) {
                        i += 1;
                    }
                    Kind::Lifetime
                }
            }
        } else if byte.is_ascii_digit() {
            while i < bytes.len() && word_byte(at(i)) {
                i += 1;
            }
            if at(i) == b'.' && at(i + 1).is_ascii_digit() {
                i += 1;
                while i < bytes.len() && word_byte(at(i)) {
                    i += 1;
                }
                Kind::Number
            } else {
                let text = source.get(start..i).unwrap_or("");
                let digits = SUFFIXES.iter().find_map(|suffix| text.strip_suffix(suffix)).unwrap_or(text);
                if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit() || b == b'_') && digits.bytes().any(|b| b.is_ascii_digit()) {
                    Kind::Int
                } else {
                    Kind::Number
                }
            }
        } else if word_byte(byte) {
            if byte == b'r' && at(i + 1) == b'#' {
                i += 2;
            }
            while i < bytes.len() && word_byte(at(i)) {
                i += 1;
            }
            Kind::Word
        } else {
            let rest = source.get(i..).unwrap_or("");
            i += SIGNS.iter().find(|sign| rest.starts_with(**sign)).map(|sign| sign.len()).unwrap_or(1);
            while i < bytes.len() && !source.is_char_boundary(i) {
                i += 1;
            }
            Kind::Sign
        };
        let end = std::cmp::min(i, bytes.len());
        i = end;
        let before = start == 0 || at(start - 1).is_ascii_whitespace();
        let after = end >= bytes.len() || at(end).is_ascii_whitespace();
        found.push(Token { kind, start, end, line: began, spaced: before && after });
    }
    found
}

/// A break of a body's source: the line, what was changed, and the broken source.
struct Break {
    line: usize,
    change: String,
    text: String,
}

fn short(text: String) -> String {
    text.chars().take(80).collect()
}

/// What a format string keeps when its own words are taken out: each `{…}` it fills in.
fn placeholders(content: &str) -> String {
    let mut kept = String::new();
    let mut chars = content.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '{' {
            if chars.peek() == Some(&'{') {
                chars.next();
                continue;
            }
            kept.push('{');
            for inner in chars.by_ref() {
                kept.push(inner);
                if inner == '}' {
                    break;
                }
            }
        } else if c == '}' && chars.peek() == Some(&'}') {
            chars.next();
        }
    }
    kept
}

/// Each break of a body's source, in order of line. Only what is inside a function's braces is broken.
fn breaks(source: &str) -> Vec<Break> {
    let all = tokens(source);
    let text = |t: &Token| source.get(t.start..t.end).unwrap_or("");
    let is = |k: usize, kind: Kind, what: &str| all.get(k).map(|t| t.kind == kind && text(t) == what).unwrap_or(false);
    // Which tokens are inside a function.
    let mut inside = vec![false; all.len()];
    let (mut depth, mut pending, mut opened): (usize, bool, Vec<usize>) = (0, false, Vec::new());
    for (k, token) in all.iter().enumerate() {
        let sign = if token.kind == Kind::Sign { text(token) } else { "" };
        if sign == "}" {
            if opened.last() == Some(&depth) {
                opened.pop();
            }
            depth = depth.saturating_sub(1);
        }
        if let Some(slot) = inside.get_mut(k) {
            *slot = !opened.is_empty();
        }
        if token.kind == Kind::Word && text(token) == "fn" {
            pending = true;
        } else if sign == ";" && pending {
            pending = false;
        } else if sign == "{" {
            depth += 1;
            if pending {
                opened.push(depth);
                pending = false;
            }
        }
    }
    // Whether the token before this one ends a value, so that a sign here joins two.
    let joins = |k: usize| match k.checked_sub(1).and_then(|p| all.get(p)) {
        Some(p) => match p.kind {
            Kind::Word => !NOT_VALUES.contains(&text(p)),
            Kind::Int | Kind::Number | Kind::Text | Kind::Char => true,
            Kind::Sign => [")", "]", "?"].contains(&text(p)),
            Kind::Lifetime => false,
        },
        None => false,
    };
    // The token that closes the bracket opened at `k`.
    let closes = |k: usize| {
        let mut level = 0usize;
        for (j, t) in all.iter().enumerate().skip(k) {
            if t.kind == Kind::Sign {
                match text(t) {
                    "(" | "[" | "{" => level += 1,
                    ")" | "]" | "}" => {
                        level = level.saturating_sub(1);
                        if level == 0 {
                            return Some(j);
                        }
                    }
                    _ => {}
                }
            }
        }
        None
    };
    let mut found: Vec<Break> = Vec::new();
    let mut put = |line: usize, change: String, start: usize, end: usize, with: &str| {
        let broken = format!("{}{}{}", source.get(..start).unwrap_or(""), with, source.get(end..).unwrap_or(""));
        if broken != source {
            found.push(Break { line, change: short(change), text: broken });
        }
    };
    for (k, token) in all.iter().enumerate() {
        if !inside.get(k).copied().unwrap_or(false) {
            continue;
        }
        let here = text(token);
        match token.kind {
            Kind::Sign => {
                let other = match here {
                    "==" => Some("!="),
                    "!=" => Some("=="),
                    "<=" => Some(">"),
                    ">=" => Some("<"),
                    "<" if token.spaced => Some(">="),
                    ">" if token.spaced => Some("<="),
                    "&&" => Some("||"),
                    "||" => Some("&&"),
                    "+" => Some("-"),
                    "-" => Some("+"),
                    "*" => Some("+"),
                    "/" => Some("*"),
                    "%" => Some("/"),
                    _ => None,
                };
                if let (Some(other), true) = (other, joins(k)) {
                    put(token.line, format!("{} to {}", here, other), token.start, token.end, other);
                }
            }
            Kind::Word => {
                if here == "true" || here == "false" {
                    let other = if here == "true" { "false" } else { "true" };
                    put(token.line, format!("{} to {}", here, other), token.start, token.end, other);
                } else if (here == "if" || here == "while") && !is(k + 1, Kind::Word, "let") {
                    // The condition runs to the block's brace, or to a match arm's arrow.
                    let mut level = 0usize;
                    let mut last = None;
                    for (j, t) in all.iter().enumerate().skip(k + 1) {
                        if t.kind == Kind::Sign {
                            let sign = text(t);
                            if level == 0 && (sign == "{" || sign == "=>") {
                                break;
                            }
                            match sign {
                                "(" | "[" | "{" => level += 1,
                                ")" | "]" | "}" => level = level.saturating_sub(1),
                                _ => {}
                            }
                        }
                        last = Some(j);
                    }
                    if let (Some(first), Some(last)) = (all.get(k + 1), last.and_then(|j| all.get(j))) {
                        let condition = source.get(first.start..last.end).unwrap_or("");
                        put(token.line, "the condition to its opposite".to_string(), first.start, last.end, &format!("!({})", condition));
                    }
                } else if here == "Some" && is(k + 1, Kind::Sign, "(") {
                    // An answer emptied. One that is matched against, and not given, is left as it is.
                    if let Some(close) = closes(k + 1) {
                        let matched = is(close + 1, Kind::Sign, "=>") || is(close + 1, Kind::Sign, "=") || is(close + 1, Kind::Sign, "|") || is(close + 1, Kind::Word, "if");
                        if let (false, Some(end)) = (matched, all.get(close)) {
                            put(token.line, "Some(…) to None".to_string(), token.start, end.end, "None");
                        }
                    }
                }
            }
            Kind::Int => {
                let digits = SUFFIXES.iter().find_map(|suffix| here.strip_suffix(suffix)).unwrap_or(here);
                let suffix = here.get(digits.len()..).unwrap_or("");
                let plain: String = digits.chars().filter(|c| *c != '_').collect();
                if let (false, Ok(value)) = (is(k.wrapping_sub(1), Kind::Sign, "."), plain.parse::<u128>()) {
                    let other = format!("{}{}", value.saturating_add(1), suffix);
                    put(token.line, format!("{} to {}", here, other), token.start, token.end, &other);
                }
            }
            Kind::Text => {
                let open = here.find('"').unwrap_or(0);
                let prefix = here.get(..open).unwrap_or("");
                let close = here.rfind('"').unwrap_or(here.len());
                let content = here.get(open + 1..close).unwrap_or("");
                // A macro's first argument says how its other arguments are written, so it keeps each place it fills.
                let formats = is(k.wrapping_sub(2), Kind::Sign, "!") && all.get(k.wrapping_sub(1)).map(|t| ["(", "[", "{"].contains(&text(t))).unwrap_or(false);
                let other = if formats {
                    format!("\"{}\"", placeholders(content))
                } else if content.is_empty() {
                    format!("{}\"x\"", prefix.trim_end_matches(|c| c == 'r' || c == '#'))
                } else {
                    format!("{}\"\"", prefix.trim_end_matches(|c| c == 'r' || c == '#'))
                };
                put(token.line, format!("{} to {}", here, other), token.start, token.end, &other);
            }
            Kind::Char => {
                let prefix = if here.starts_with('b') { "b" } else { "" };
                let other = if here.ends_with("'x'") { format!("{}'y'", prefix) } else { format!("{}'x'", prefix) };
                put(token.line, format!("{} to {}", here, other), token.start, token.end, &other);
            }
            Kind::Number | Kind::Lifetime => {}
        }
    }
    found.sort_by_key(|b| b.line);
    found
}

/// Copies a folder, without what Cargo builds and without git's own folder. A link is not followed.
fn copy(from: &Path, to: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(to)?;
    for entry in std::fs::read_dir(from)? {
        let entry = entry?;
        let name = entry.file_name();
        let kind = entry.file_type()?;
        if kind.is_dir() {
            if name != "target" && name != ".git" {
                copy(&entry.path(), &to.join(&name))?;
            }
        } else if kind.is_file() {
            std::fs::copy(entry.path(), to.join(&name))?;
        }
    }
    Ok(())
}

/// Runs a command, and stops it when it takes too long. Gives whether it ended well.
fn finished(command: &mut Command, seconds: u64) -> bool {
    let mut child = match command.stdin(Stdio::null()).spawn() {
        Ok(child) => child,
        Err(_) => return false,
    };
    let began = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) => return status.success(),
            Ok(None) if began.elapsed() < Duration::from_secs(seconds) => std::thread::sleep(Duration::from_millis(20)),
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return false;
            }
        }
    }
}

/// How many examples all passed in `folder`, or none when they don't build, don't finish, or don't all pass.
/// `said` is where the examples program's result is kept, and `loud` lets the build say why it failed.
fn examples(folder: &Path, target: &Path, said: &Path, loud: bool) -> Option<u64> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut build = Command::new(cargo);
    build.args(["build", "--quiet", "--offline", "--example", "examples"]).current_dir(folder).env("CARGO_TARGET_DIR", target).stdout(Stdio::null());
    if !loud {
        build.stderr(Stdio::null());
    }
    if !finished(&mut build, BUILD_SECONDS) {
        return None;
    }
    let out = std::fs::File::create(said).ok()?;
    let mut run = Command::new(target.join("debug").join("examples").join("examples"));
    run.arg("examples").current_dir(folder).stdout(Stdio::from(out)).stderr(if loud { Stdio::inherit() } else { Stdio::null() });
    if !finished(&mut run, SECONDS) {
        return None;
    }
    // The examples program's own last line: {"passed": n, "of": n, "failed": []}.
    let printed = std::fs::read_to_string(said).ok()?;
    let last = printed.trim_end().lines().last()?;
    let rest = last.strip_prefix("{\"passed\": ")?.strip_suffix(", \"failed\": []}")?;
    let (passed, of) = rest.split_once(", \"of\": ")?;
    let (passed, of) = (passed.parse::<u64>().ok()?, of.parse::<u64>().ok()?);
    if passed == of && of > 0 { Some(of) } else { None }
}

fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// The result's line, or none when the examples don't all pass on the bodies as they are.
fn run(folder: &Path, target: &Path, said: &Path, only: &str) -> Option<String> {
    let whole = examples(folder, target, said, true)?;
    let mut count = 0usize;
    let mut survivors: Vec<String> = Vec::new();
    for (_, path) in BODIES.iter().filter(|(key, _)| only.is_empty() || *key == only) {
        let file = folder.join(path);
        let source = match std::fs::read_to_string(&file) {
            Ok(source) => source,
            Err(_) => continue,
        };
        for broken in breaks(&source) {
            count += 1;
            if std::fs::write(&file, &broken.text).is_err() {
                continue;
            }
            if examples(folder, target, said, false) == Some(whole) {
                survivors.push(format!("{{\"file\": {}, \"line\": {}, \"change\": {}}}", quoted(path), broken.line, quoted(&broken.change)));
            }
        }
        let _ = std::fs::write(&file, &source);
    }
    Some(format!("{{\"breaks\": {}, \"survivors\": [{}]}}", count, survivors.join(", ")))
}

fn main() {
    // With this, a judged node as <flow>/<node>, its body alone is broken, and its examples alone are run.
    let only = std::env::var("FLOW_JUDGE_ONLY").unwrap_or_default();
    if !only.is_empty() && !BODIES.iter().any(|(key, _)| *key == only) {
        println!("{{\"error\": {}}}", quoted(&format!("{} is no node of this package that has examples", only)));
        std::process::exit(2);
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let work = std::env::temp_dir().join(format!("flow-mutation-{}", std::process::id()));
    let folder = work.join("package");
    // The copy is built in a folder of its own, so that nothing the package has built is written over.
    let target = work.join("target");
    let result = match copy(&root, &folder) {
        Ok(()) => run(&folder, &target, &work.join("said"), &only),
        Err(why) => {
            eprintln!("the package can't be copied: {}", why);
            let _ = std::fs::remove_dir_all(&work);
            std::process::exit(1);
        }
    };
    let _ = std::fs::remove_dir_all(&work);
    match result {
        Some(line) => println!("{}", line),
        None => {
            eprintln!("the examples don't all pass as the body is, so there is nothing to break");
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each break of a source: its line, what it is called, and the line as it is broken.
    fn changes(source: &str) -> Vec<(usize, String, String)> {
        breaks(source).into_iter().map(|b| (b.line, b.change, b.text.lines().nth(b.line - 1).unwrap_or("").trim().to_string())).collect()
    }

    fn names(source: &str) -> Vec<String> {
        changes(source).into_iter().map(|(_, change, _)| change).collect()
    }

    #[test]
    fn only_what_is_inside_a_function_is_broken() {
        let source = "#![allow(unused)]\nuse crate::types;\nconst LIMIT: u32 = 3;\nstatic NAME: &str = \"n\";\ntrait T { fn f(&self) -> bool; }\n\npub fn body() -> bool {\n    1 == 2\n}\nconst AFTER: bool = true;\n";
        assert_eq!(changes(source), vec![
            (8, "1 to 2".to_string(), "2 == 2".to_string()),
            (8, "== to !=".to_string(), "1 != 2".to_string()),
            (8, "2 to 3".to_string(), "1 == 3".to_string()),
        ]);
    }

    #[test]
    fn a_sign_is_broken_where_it_joins_two_values() {
        let source = "fn f(a: i64, b: i64, p: &i64, v: Vec<i64>) -> bool {\n    let n: Option<i64> = \"7\".parse::<i64>().ok();\n    let m = -a + *p - b * a / b % a;\n    a < b || a >= b && a != b || a > b || a <= b\n}\n";
        assert_eq!(names(source), vec!["\"7\" to \"\"", "+ to -", "- to +", "* to +", "/ to *", "% to /",
            "< to >=", "|| to &&", ">= to <", "&& to ||", "!= to ==", "|| to &&", "> to <=", "|| to &&", "<= to >"]);
        // A closure with no argument, a reference and a return type are no signs between two values.
        assert_eq!(names("fn f() -> impl Fn() -> bool {\n    let g = || true;\n    let r = &g;\n    move || r()\n}\n"), vec!["true to false"]);
    }

    #[test]
    fn a_constant_is_changed() {
        let source = "fn f(t: (u8, u8), s: &'static str) -> String {\n    let n = 1_000u64 + 7;\n    let x = t.0 as f64 + 1.5 + 0x1f as f64;\n    let c = 'a' == 'x';\n    let e = \"\";\n    let r = r#\"a \"b\"\"#;\n    format!(\"{}: {{no}} {n:>3} of {}\", s, e)\n}\n";
        assert_eq!(changes(source), vec![
            (2, "1_000u64 to 1001u64".to_string(), "let n = 1001u64 + 7;".to_string()),
            (2, "+ to -".to_string(), "let n = 1_000u64 - 7;".to_string()),
            (2, "7 to 8".to_string(), "let n = 1_000u64 + 8;".to_string()),
            (3, "+ to -".to_string(), "let x = t.0 as f64 - 1.5 + 0x1f as f64;".to_string()),
            (3, "+ to -".to_string(), "let x = t.0 as f64 + 1.5 - 0x1f as f64;".to_string()),
            (4, "'a' to 'x'".to_string(), "let c = 'x' == 'x';".to_string()),
            (4, "== to !=".to_string(), "let c = 'a' != 'x';".to_string()),
            (4, "'x' to 'y'".to_string(), "let c = 'a' == 'y';".to_string()),
            (5, "\"\" to \"x\"".to_string(), "let e = \"x\";".to_string()),
            (6, "r#\"a \"b\"\"# to \"\"".to_string(), "let r = \"\";".to_string()),
            (7, "\"{}: {{no}} {n:>3} of {}\" to \"{}{n:>3}{}\"".to_string(), "format!(\"{}{n:>3}{}\", s, e)".to_string()),
        ]);
    }

    #[test]
    fn a_condition_is_made_its_opposite() {
        let source = "fn f(a: u8, xs: &[u8]) -> u8 {\n    if a == 1 && xs.iter().any(|x| { *x == a }) {\n        return 1;\n    }\n    if let Some(first) = xs.first() {\n        return *first;\n    }\n    while a > 250 {}\n    match a {\n        n if n > 3 => n,\n        _ => a,\n    }\n}\n";
        let found = changes(source);
        let opposite: Vec<&(usize, String, String)> = found.iter().filter(|(_, change, _)| change == "the condition to its opposite").collect();
        assert_eq!(opposite, vec![
            &(2, "the condition to its opposite".to_string(), "if !(a == 1 && xs.iter().any(|x| { *x == a })) {".to_string()),
            &(8, "the condition to its opposite".to_string(), "while !(a > 250) {}".to_string()),
            &(10, "the condition to its opposite".to_string(), "n if !(n > 3) => n,".to_string()),
        ]);
    }

    #[test]
    fn an_answer_is_emptied_and_what_is_matched_is_left() {
        let source = "fn f(a: Option<u8>) -> Result<Option<u8>, ()> {\n    match a {\n        Some(n) if n > 3 => Ok(Some(n)),\n        Some(n) | Some(n) => Ok(Some(g(n, (n, n)))),\n        None => Ok(None),\n    }\n}\n";
        let found: Vec<String> = changes(source).into_iter().filter(|(_, change, _)| change == "Some(…) to None").map(|(_, _, line)| line).collect();
        assert_eq!(found, vec!["Some(n) if n > 3 => Ok(None),", "Some(n) | Some(n) => Ok(None),"]);
    }

    #[test]
    fn what_is_in_text_or_in_a_comment_is_no_sign() {
        let source = "fn f<'a>(s: &'a str) -> &'a str {\n    // a == b, and 1 + 1\n    /* if x { /* y */ } */\n    let quote = '\"';\n    let escaped = '\\'';\n    s // \"\n}\n";
        assert_eq!(names(source), vec!["'\"' to 'x'", "'\\'' to 'x'"]);
    }

    #[test]
    fn each_break_changes_one_place() {
        let source = "fn f(a: u8) -> Option<u8> {\n    if a == 1 { Some(a + 1) } else { None }\n}\n";
        for broken in breaks(source) {
            assert_ne!(broken.text, source, "{}", broken.change);
            assert_eq!(broken.text.lines().count(), source.lines().count(), "{}", broken.change);
        }
        assert_eq!(names(source), vec!["the condition to its opposite", "== to !=", "1 to 2", "Some(…) to None", "+ to -", "1 to 2"]);
    }

    #[test]
    fn the_result_is_one_line_of_json() {
        assert_eq!(quoted("a \"b\" \\ \n"), "\"a \\\"b\\\" \\\\ \\u000a\"");
    }
}
