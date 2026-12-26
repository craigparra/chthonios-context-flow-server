/// A command's function, as a test calls it: the arguments, standard input, standard output and standard error.
type Entry<'a> = &'a dyn Fn(Vec<std::ffi::OsString>, &mut dyn Read, &mut dyn Write, &mut dyn Write) -> i32;

/// Calls a command in this process. Gives its exit code, and what it wrote to standard output and to standard error.
fn call(entry: Entry, args: &[&str], stdin: &[u8]) -> (i32, Vec<u8>, Vec<u8>) {
    call_with(entry, args.iter().map(|argument| std::ffi::OsString::from(*argument)).collect(), stdin)
}

fn call_with(entry: Entry, args: Vec<std::ffi::OsString>, stdin: &[u8]) -> (i32, Vec<u8>, Vec<u8>) {
    let mut given = stdin;
    let mut out: Vec<u8> = Vec::new();
    let mut err: Vec<u8> = Vec::new();
    let code = entry(args, &mut given, &mut out, &mut err);
    (code, out, err)
}

/// Standard output that can't be written to: every write fails in the way given.
struct Unwritable(std::io::ErrorKind);

impl Write for Unwritable {
    fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
        Err(self.0.into())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Err(self.0.into())
    }
}

/// Calls a command whose standard output can't be written to. Gives its exit code and what it wrote to standard error.
fn call_unwritable(entry: Entry, args: &[&str], stdin: &[u8], how: std::io::ErrorKind) -> (i32, Vec<u8>) {
    let mut given = stdin;
    let mut err: Vec<u8> = Vec::new();
    let code = entry(args.iter().map(|argument| std::ffi::OsString::from(*argument)).collect(), &mut given, &mut Unwritable(how), &mut err);
    (code, err)
}

fn shown(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// One case: the command is given the case's arguments and standard input, and must give its exit code and write
/// what it holds: an ending's plain field and a newline, the rest as JSON, or nothing.
fn check(entry: Entry, case: &json::Value) -> Result<(), String> {
    let args: Vec<&str> = part(case, "args").as_array().map(|args| args.iter().filter_map(|argument| argument.as_str()).collect()).unwrap_or_default();
    let (code, out, err) = call(entry, &args, part(case, "stdin").as_str().unwrap_or("").as_bytes());
    if part(case, "exit").text() != code.to_string() {
        return Err(format!("the exit code is {}, not {}: {}", code, part(case, "exit").text(), shown(&err)));
    }
    if code == 0 && !err.is_empty() {
        return Err(format!("it wrote to standard error: {}", shown(&err)));
    }
    if let Some(plain) = part(case, "plain").as_str() {
        if out != format!("{}\n", plain).as_bytes() {
            return Err(format!("it wrote {:?}, not {:?} and a newline", shown(&out), plain));
        }
    } else if let Some(want) = case.get("json") {
        let text = String::from_utf8(out).map_err(|why| format!("what it wrote isn't UTF-8: {}", why))?;
        if !text.ends_with('\n') || text.trim_end_matches('\n').contains('\n') {
            return Err(format!("it wrote {:?}, which isn't one line", text));
        }
        same("what it wrote", &json::parse(&text)?, want)?;
    } else if out.is_empty() {
        // Nothing is written, so nothing can fail to be.
        return Ok(());
    } else {
        return Err(format!("it wrote {:?}, and should write nothing", shown(&out)));
    }
    // The same run, where nobody reads the output: 141, and nothing said. Where the output can't be written for
    // another reason: 1, and one line that says so.
    let stdin = part(case, "stdin").as_str().unwrap_or("").as_bytes();
    let (code, err) = call_unwritable(entry, &args, stdin, std::io::ErrorKind::BrokenPipe);
    if code != 141 || !err.is_empty() {
        return Err(format!("with nobody reading, the exit code is {}, not 141, and it said {:?}", code, shown(&err)));
    }
    let (code, err) = call_unwritable(entry, &args, stdin, std::io::ErrorKind::PermissionDenied);
    let said = shown(&err);
    if code != 1 || !said.contains("the result can't be written: ") || said.trim_end_matches('\n').lines().count() != 1 {
        return Err(format!("with output that can't be written, the exit code is {}, not 1, and it said {:?}", code, said));
    }
    Ok(())
}

/// What every command refuses, as Lean lists it in the command's fixture. Given a refusal's arguments and its
/// standard input, which is none where it is null, the command gives the exit code listed, writes nothing to
/// standard output, and says something on standard error. A fixture that lists no refusal fails.
fn listed(path: &str, entry: Entry) {
    let file = common::fixture(path);
    let listed = part(&file, "refusals").as_array().cloned().unwrap_or_default();
    assert!(!listed.is_empty(), "{} lists no refusal", path);
    let mut failed = Vec::new();
    for case in listed.iter() {
        let name = part(case, "name").as_str().unwrap_or("?");
        let args: Vec<&str> = part(case, "args").as_array().map(|args| args.iter().filter_map(|argument| argument.as_str()).collect()).unwrap_or_default();
        let (code, out, err) = call(entry, &args, part(case, "stdin").as_str().unwrap_or("").as_bytes());
        if part(case, "exit").text() != code.to_string() {
            failed.push(format!("{}, refusal {}: the exit code is {}, not {}: {}", path, name, code, part(case, "exit").text(), shown(&err)));
        } else if !out.is_empty() {
            failed.push(format!("{}, refusal {}: it wrote {:?}, and should write nothing", path, name, shown(&out)));
        } else if err.is_empty() {
            failed.push(format!("{}, refusal {}: it said nothing on standard error", path, name));
        }
    }
    assert!(failed.is_empty(), "\n{}\n", failed.join("\n"));
}

/// What every command does with its arguments: it says how it is used, with each switch, and it refuses what it
/// can't take with the exit code for it and one message, never with a panic. `other` is arguments that give a field
/// of the input, where the command has any: `--json` and `--input` take none beside them.
fn arguments(entry: Entry, switches: &[&str], other: &[&str]) {
    let (code, out, err) = call(entry, &["--help"], b"");
    assert_eq!((code, shown(&err)), (0, String::new()), "--help");
    let help = shown(&out);
    assert!(help.contains("Usage: "), "{}", help);
    for switch in switches.iter().chain(["--json", "--input", "--help"].iter()) {
        assert!(help.contains(switch), "the help doesn't name {}: {}", switch, help);
    }
    // Asked for help, it helps, whatever else is among the arguments.
    let (code, out, err) = call(entry, &["--no-such-switch-as-this", "--help"], b"");
    assert_eq!((code, shown(&err)), (0, String::new()), "--help after a switch the command hasn't");
    assert_eq!(shown(&out), help, "--help after a switch the command hasn't");
    // --json and --input take the whole input: with an argument that gives a field, 2, before anything is read.
    if !other.is_empty() {
        for whole in ["--json", "--input=/no/such/folder/as/this/input.json"] {
            let args: Vec<&str> = [whole].iter().chain(other.iter()).copied().collect();
            let (code, out, err) = call(entry, &args, b"{}");
            assert_eq!((code, shown(&out)), (2, String::new()), "{:?}: {}", args, shown(&err));
            assert!(shown(&err).contains("--json and --input take the whole input as JSON"), "{:?}: {}", args, shown(&err));
        }
    }
    // Arguments that are wrong: 2, with a message and nothing written. clap's own --version is off.
    let wrong: [&[&str]; 5] = [&["--no-such-switch-as-this"], &["--version"], &["--json", "--input"],
        &["--input", "/no/such/folder/as/this/input.json"], &["--json", "--input=/no/such/folder/as/this/input.json"]];
    for args in wrong {
        let (code, out, err) = call(entry, args, b"");
        assert_eq!((code, shown(&out)), (2, String::new()), "{:?}: {}", args, shown(&err));
        assert!(!err.is_empty() && !shown(&err).contains("panicked"), "{:?}: {}", args, shown(&err));
    }
    // An input that can't be the flow's: 3, with one line that starts with the command's name, and nothing written.
    // The last five are numbers a request may not hold: an exponent of five digits, and a whole number of more than
    // 4,300 digits.
    let long = format!("[{}]", "9".repeat(4301));
    let refused: [(&[&str], &[u8], &str); 9] = [(&["--json"], b"{", ""), (&["--json"], b"\xff", ""), (&["--json"], b"", ""), (&["--json"], b"{} {}", ""),
        (&["--json", "--json"], b"[1e2000000]", "for a request"), (&["--json"], b"[1e10000]", "for a request"),
        (&["--json"], b"{\"unread\":[2.5E-00001]}", "for a request"), (&["--json"], b"[1e-10000]", "for a request"),
        (&["--json"], long.as_bytes(), "for a request")];
    for (args, stdin, word) in refused {
        let (code, out, err) = call(entry, args, stdin);
        assert_eq!((code, shown(&out)), (3, String::new()), "{:?} with {:?}: {}", args, shown(stdin), shown(&err));
        let said = shown(&err);
        assert!(said.ends_with('\n') && said.trim_end_matches('\n').lines().count() == 1 && said.contains(": "), "{:?}: {}", args, said);
        assert!(said.trim_end().ends_with(word), "{:?} with {:?}: {}", args, shown(stdin).chars().take(40).collect::<String>(), said);
    }
    // A number within a request's limits isn't refused for its size, and a number that isn't whole has no limit of
    // digits: it is as long as the text that gives it.
    let (_, _, err) = call(entry, &["--json"], format!("[1e9999, {}, 0.{}, {}e0]", "9".repeat(4300), "9".repeat(5000), "9".repeat(5000)).as_bytes());
    assert!(!shown(&err).contains("for a request"), "{}", shown(&err));
    // An argument that isn't UTF-8: 3, as for standard input that isn't.
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        let mut path = b"--input=".to_vec();
        path.push(0xff);
        let (code, out, err) = call_with(entry, vec![std::ffi::OsString::from_vec(path)], b"{}");
        assert_eq!((code, shown(&out)), (3, String::new()), "an argument that isn't UTF-8: {}", shown(&err));
    }
}

/// A run Lean made with answers the command hasn't. `library` runs the same input through the library, with the
/// answers the command has, and the command must stop as that run did: where it reached a body nobody has written,
/// with exactly 5, nothing written, and one line that names the node; where it rested, with a command's code for a
/// rest, and that rest written.
fn unanswered(name: &str, entry: Entry, case: &json::Value, library: &dyn Fn(&json::Value) -> Result<Result<Rest, Fault>, String>) -> Result<(), String> {
    let ran = library(part(case, "in")).map_err(|why| format!("the library doesn't read the input: {}", why))?;
    let (code, out, err) = call(entry, &["--json"], part(case, "in").text().as_bytes());
    let (wrote, said) = (shown(&out), shown(&err));
    match ran {
        Err(fault @ Fault::NoBody { .. }) => {
            if (code, wrote.as_str(), said.as_str()) != (5, "", format!("{}: {}\n", name, fault).as_str()) {
                return Err(format!("the library reached a body that isn't written ({}), and the exit code is {}, with {:?} written and {:?} said", fault, code, wrote, said));
            }
            if !said.ends_with(" has no body yet\n") {
                return Err(format!("it said {:?}, which doesn't say a body isn't written", said));
            }
            Ok(())
        }
        Err(fault) => {
            if code == 3 && wrote.is_empty() && said == format!("{}: {}\n", name, fault) {
                Ok(())
            } else {
                Err(format!("the library stopped with {}, and the exit code is {}, with {:?} said", fault, code, said))
            }
        }
        Ok(rest) => {
            let quiet = code == 0 && wrote.is_empty();
            let written = [0, 1, 4].contains(&code) && wrote == format!("{}\n", rest.to_json().text());
            if said.is_empty() && (quiet || written) {
                Ok(())
            } else {
                Err(format!("the library rested with {}, and the exit code is {}, with {:?} written and {:?} said", rest.to_json().text(), code, wrote, said))
            }
        }
    }
}
