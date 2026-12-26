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
        Ok(())
    } else if let Some(want) = case.get("json") {
        let text = String::from_utf8(out).map_err(|why| format!("what it wrote isn't UTF-8: {}", why))?;
        if !text.ends_with('\n') || text.trim_end_matches('\n').contains('\n') {
            return Err(format!("it wrote {:?}, which isn't one line", text));
        }
        same("what it wrote", &json::parse(&text)?, want)
    } else if out.is_empty() {
        Ok(())
    } else {
        Err(format!("it wrote {:?}, and should write nothing", shown(&out)))
    }
}

/// What every command does with its arguments: it says how it is used, with each switch, and it refuses what it
/// can't take with the exit code for it and one message, never with a panic.
fn arguments(entry: Entry, switches: &[&str]) {
    let (code, out, err) = call(entry, &["--help"], b"");
    assert_eq!((code, shown(&err)), (0, String::new()), "--help");
    let help = shown(&out);
    assert!(help.contains("Usage: "), "{}", help);
    for switch in switches.iter().chain(["--json", "--input", "--help"].iter()) {
        assert!(help.contains(switch), "the help doesn't name {}: {}", switch, help);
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
    let refused: [(&[&str], &[u8]); 5] = [(&["--json"], b"{"), (&["--json"], b"\xff"), (&["--json"], b""), (&["--json"], b"{} {}"),
        (&["--json", "--json"], b"[1e2000000]")];
    for (args, stdin) in refused {
        let (code, out, err) = call(entry, args, stdin);
        assert_eq!((code, shown(&out)), (3, String::new()), "{:?} with {:?}: {}", args, shown(stdin), shown(&err));
        let said = shown(&err);
        assert!(said.ends_with('\n') && said.trim_end_matches('\n').lines().count() == 1 && said.contains(": "), "{:?}: {}", args, said);
    }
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

/// A run Lean made with answers the command hasn't: given its input, the command still stops as a command does.
/// Where it reaches a body nobody has written, its code is 5 and its message names the node.
fn unanswered(entry: Entry, case: &json::Value) -> Result<(), String> {
    let (code, out, err) = call(entry, &["--json"], part(case, "in").text().as_bytes());
    let said = shown(&err);
    match code {
        0 | 1 | 4 if err.is_empty() => Ok(()),
        3 if out.is_empty() && said.ends_with('\n') => Ok(()),
        5 if out.is_empty() && said.ends_with(" has no body yet\n") => Ok(()),
        _ => Err(format!("the exit code is {}, with {:?} written and {:?} said", code, shown(&out), said)),
    }
}
