/// How a field is given as a switch.
enum Kind {
    /// The switch's text is the value.
    Text,
    /// The switch's text is read as JSON.
    Json,
    /// The switch, and its opposite: the opposite's name among the arguments, its switch, and what its help says.
    Flag { no_id: &'static str, no_long: &'static str, no_help: &'static str },
}

/// A field of the flow's input that is a switch.
struct Switch {
    field: &'static str,
    /// Its name among the arguments.
    id: &'static str,
    /// Its switch, without the two lines before it.
    long: &'static str,
    kind: Kind,
    /// Whether the field must be given.
    required: bool,
    help: &'static str,
}

/// A command, as its binding and its flow give it.
struct Shape {
    name: &'static str,
    about: &'static str,
    /// Whether the flow's input is a record, which switches can build.
    record: bool,
    /// The field plain text fills, and what the help says of it.
    content: Option<(&'static str, &'static str)>,
    switches: &'static [Switch],
    /// By the case of an ending: the field that is written as plain text.
    plain: &'static [(&'static str, &'static str)],
    /// The endings that mean failure.
    fails: &'static [&'static str],
    /// The handoffs that are a quiet success, each by its flow and its node.
    quiet: &'static [(&'static str, &'static str)],
}

/// The input isn't the flow's, isn't JSON or isn't UTF-8, or a body broke its node's contract.
const WRONG_INPUT: i32 = 3;
/// The run rests without ending.
const RESTS: i32 = 4;
/// A body nobody has written was reached.
const NO_BODY: i32 = 5;
/// Whoever was reading the result stopped reading.
const NOBODY_READS: i32 = 141;

/// What a command's function gives `serve`: the input read from JSON and the flow run, or why the JSON isn't the
/// flow's input.
type Run<'a> = &'a dyn Fn(&json::Value) -> Result<Result<Rest, Fault>, String>;

/// Why a command stops before it runs its flow.
enum Refused {
    /// The arguments are wrong, as clap says it.
    Arguments(clap::Error),
    /// The input can't be the flow's.
    Input(String),
}

/// The parser of a command's arguments. clap's own `--version` is off, and a switch given twice takes the last.
fn parser(shape: &Shape) -> Command {
    let mut command = Command::new(shape.name)
        .no_binary_name(true)
        .disable_version_flag(true)
        .args_override_self(true)
        .about(shape.about)
        .arg(
            Arg::new("json")
                .long("json")
                .action(ArgAction::SetTrue)
                .help("read the whole input as JSON, from standard input or --input, and write the result as JSON"),
        )
        .arg(Arg::new("input").long("input").value_name("FILE").action(ArgAction::Set).help("read the whole input as JSON from FILE"));
    for switch in shape.switches {
        let valued = |name: &'static str| {
            Arg::new(switch.id).long(switch.long).value_name(name).action(ArgAction::Set).allow_negative_numbers(true).help(switch.help)
        };
        command = match switch.kind {
            Kind::Text => command.arg(valued("TEXT")),
            Kind::Json => command.arg(valued("JSON")),
            Kind::Flag { no_id, no_long, no_help } => command
                .arg(Arg::new(switch.id).long(switch.long).action(ArgAction::SetTrue).overrides_with(no_id).help(switch.help))
                .arg(Arg::new(no_id).long(no_long).action(ArgAction::SetTrue).overrides_with(switch.id).help(no_help)),
        };
    }
    if let Some((_, help)) = shape.content {
        command = command
            .arg(Arg::new("content").value_name("TEXT").num_args(0..).action(ArgAction::Append).allow_negative_numbers(true).help(help));
    }
    command
}

/// Writes what clap says, help to standard output and anything else to standard error, and gives its exit code:
/// 0 for help, and 2 where the arguments are wrong.
fn stopped(stop: &clap::Error, stdout: &mut dyn Write, stderr: &mut dyn Write) -> i32 {
    let text = stop.render().to_string();
    let _ = if stop.use_stderr() { stderr.write_all(text.as_bytes()) } else { stdout.write_all(text.as_bytes()).and_then(|_| stdout.flush()) };
    stop.exit_code()
}

fn fault(stderr: &mut dyn Write, name: &str, why: &str, code: i32) -> i32 {
    let _ = writeln!(stderr, "{}: {}", name, why);
    code
}

fn read(stdin: &mut dyn Read) -> Result<Vec<u8>, Refused> {
    let mut data = Vec::new();
    match stdin.read_to_end(&mut data) {
        Ok(_) => Ok(data),
        Err(why) => Err(Refused::Input(format!("standard input can't be read: {}", why))),
    }
}

/// The bytes as text. They are UTF-8, whatever the locale says.
fn decoded(data: Vec<u8>) -> Result<String, Refused> {
    String::from_utf8(data).map_err(|why| Refused::Input(format!("the input isn't UTF-8: {}", why.utf8_error())))
}

/// JSON from text a stranger wrote. Its numbers are held to a request's limits before any is read.
fn parsed(text: &str, what: &str) -> Result<json::Value, Refused> {
    json::bounded(text).and_then(|_| json::parse(text)).map_err(|why| Refused::Input(format!("{} isn't JSON the flow can read: {}", what, why)))
}

/// The whole input as JSON, from the file `--input` names or from standard input.
fn whole(command: &mut Command, given: &ArgMatches, stdin: &mut dyn Read) -> Result<json::Value, Refused> {
    let data = match given.get_one::<String>("input") {
        Some(path) => match std::fs::read(path) {
            Ok(data) => data,
            Err(why) => return Err(Refused::Arguments(command.error(ErrorKind::Io, format!("--input: {}: {}", path, why)))),
        },
        None => read(stdin)?,
    };
    parsed(&decoded(data)?, "the input")
}

/// What a switch gives its field, where it was given: its text, or which of the switch and its opposite.
fn switched(given: &ArgMatches, switch: &Switch) -> Option<Result<bool, String>> {
    match switch.kind {
        Kind::Flag { no_id, .. } => {
            if given.get_flag(switch.id) {
                Some(Ok(true))
            } else if given.get_flag(no_id) {
                Some(Ok(false))
            } else {
                None
            }
        }
        _ => given.get_one::<String>(switch.id).map(|text| Err(text.clone())),
    }
}

/// The flow's input as JSON, from the arguments and standard input.
fn input(shape: &Shape, command: &mut Command, given: &ArgMatches, stdin: &mut dyn Read) -> Result<json::Value, Refused> {
    if !shape.record {
        return whole(command, given, stdin);
    }
    let asked = given.get_flag("json") || given.get_one::<String>("input").is_some();
    let content: Vec<&str> = match shape.content {
        Some(_) => given.get_many::<String>("content").map(|words| words.map(|word| word.as_str()).collect()).unwrap_or_default(),
        None => Vec::new(),
    };
    let any = shape.switches.iter().any(|switch| switched(given, switch).is_some());
    if asked && (any || !content.is_empty()) {
        let why = "--json and --input take the whole input as JSON: leave out the other arguments";
        return Err(Refused::Arguments(command.error(ErrorKind::ArgumentConflict, why)));
    }
    // With no content field, the switches build the input, and with none given it is read as JSON.
    if asked || (shape.content.is_none() && !any) {
        return whole(command, given, stdin);
    }
    let mut fields = std::collections::BTreeMap::new();
    for switch in shape.switches {
        let value = match switched(given, switch) {
            Some(Ok(flag)) => json::Value::Bool(flag),
            Some(Err(text)) => match switch.kind {
                Kind::Json => parsed(&text, &format!("--{}", switch.long))?,
                _ => json::Value::Str(text),
            },
            None if switch.required => {
                let why = format!("--{} is needed", switch.long);
                return Err(Refused::Arguments(command.error(ErrorKind::MissingRequiredArgument, why)));
            }
            // A field that needn't be given is null without its switch.
            None => json::Value::Null,
        };
        fields.insert(switch.field.to_string(), value);
    }
    if let Some((field, _)) = shape.content {
        let text = if content.is_empty() {
            // The text on standard input, less one final newline, which is what a shell's echo adds.
            let mut text = decoded(read(stdin)?)?;
            if text.ends_with('\n') {
                text.pop();
            }
            text
        } else {
            content.join(" ")
        };
        fields.insert(field.to_string(), json::Value::Str(text));
    }
    Ok(json::Value::Obj(fields))
}

/// Writes how the run rested, and gives the exit code. A quiet handoff writes nothing: it is an acknowledgement.
fn finish(shape: &Shape, rest: &Rest, as_json: bool, stdout: &mut dyn Write, stderr: &mut dyn Write) -> i32 {
    let mut code = RESTS;
    let mut field = None;
    match rest {
        Rest::HandedOff { flow, node, .. } if shape.quiet.contains(&(*flow, *node)) => return 0,
        Rest::Ended { case, .. } => {
            code = if shape.fails.contains(case) { 1 } else { 0 };
            if !as_json {
                field = shape.plain.iter().find(|(ending, _)| ending == case).map(|(_, field)| *field);
            }
        }
        _ => {}
    }
    let j = rest.to_json();
    let plain = field.and_then(|field| j.get("value")?.get(field)?.as_str());
    let mut text = match plain {
        Some(plain) => plain.to_string(),
        None => j.text(),
    };
    text.push('\n');
    match stdout.write_all(text.as_bytes()).and_then(|_| stdout.flush()) {
        Ok(()) => code,
        Err(why) if why.kind() == std::io::ErrorKind::BrokenPipe => NOBODY_READS,
        Err(why) => fault(stderr, shape.name, &format!("the result can't be written: {}", why), 1),
    }
}

/// Reads a command's input, runs its flow through the library, and writes how the run rested.
fn serve(shape: &Shape, args: Vec<OsString>, stdin: &mut dyn Read, stdout: &mut dyn Write, stderr: &mut dyn Write, run: Run) -> i32 {
    let mut command = parser(shape);
    // clap is given text. An argument that isn't UTF-8 is refused below, once the arguments are known to be the command's.
    let texts: Vec<String> = args.iter().map(|argument| argument.to_string_lossy().into_owned()).collect();
    // Asked for help beside a switch the command hasn't, it helps, as argparse does: help is given before the rest is judged.
    let asks_help = texts.iter().take_while(|argument| argument.as_str() != "--").any(|argument| argument == "--help" || argument == "-h");
    let given = match command.try_get_matches_from_mut(texts) {
        Ok(given) => given,
        Err(stop) if stop.kind() == ErrorKind::UnknownArgument && asks_help => match command.try_get_matches_from_mut(["--help"]) {
            Ok(_) => return stopped(&stop, stdout, stderr),
            Err(help) => return stopped(&help, stdout, stderr),
        },
        Err(stop) => return stopped(&stop, stdout, stderr),
    };
    if args.iter().any(|argument| argument.to_str().is_none()) {
        return fault(stderr, shape.name, "an argument isn't UTF-8", WRONG_INPUT);
    }
    let j = match input(shape, &mut command, &given, stdin) {
        Ok(j) => j,
        Err(Refused::Arguments(stop)) => return stopped(&stop, stdout, stderr),
        Err(Refused::Input(why)) => return fault(stderr, shape.name, &why, WRONG_INPUT),
    };
    match run(&j) {
        Err(why) => fault(stderr, shape.name, &why, WRONG_INPUT),
        Ok(Err(lack @ Fault::NoBody { .. })) => fault(stderr, shape.name, &lack.to_string(), NO_BODY),
        Ok(Err(broken)) => fault(stderr, shape.name, &broken.to_string(), WRONG_INPUT),
        Ok(Ok(rest)) => finish(shape, &rest, given.get_flag("json"), stdout, stderr),
    }
}
