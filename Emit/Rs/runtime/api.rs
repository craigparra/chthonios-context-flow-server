const JSON: &str = "application/json";
const TEXT: &str = "text/plain";

/// The description the generator wrote from the flows' types. The router serves it at `/openapi.json`, and derives
/// none of its own.
pub const OPENAPI: &str = include_str!("openapi.json");

/// A field of a flow's input that a query parameter carries, for a request of plain text.
struct Query {
    name: &'static str,
    /// Whether the field must be given.
    required: bool,
    /// Whether the parameter's text is read as JSON. Otherwise it is the field's text.
    as_json: bool,
}

/// An operation, as its binding and its flow give it.
struct Shape {
    /// The field plain text fills, where the operation takes plain text.
    content: Option<&'static str>,
    query: &'static [Query],
    /// By the case of an ending: the field that is given as plain text.
    plain: &'static [(&'static str, &'static str)],
    /// The endings that mean failure.
    fails: &'static [&'static str],
    /// The handoffs that are a quiet success, each by its flow and its node.
    quiet: &'static [(&'static str, &'static str)],
}

/// What a router's runs are given: what answers the provided interfaces, and what answers for the effect and
/// relation nodes. A request's run borrows both as its `Context`.
struct Given<P, S> {
    provided: P,
    supplied: S,
}

/// What was sent: the content type without its parameters, the `Accept` header, the query and the bytes.
struct Sent {
    kind: String,
    accept: String,
    query: String,
    body: Bytes,
}

/// What an operation's function gives `serve`: the input read from JSON and the flow run, or why the JSON isn't the
/// flow's input.
type Run<'a> = &'a dyn Fn(&json::Value) -> Result<Result<Rest, Fault>, String>;

fn replied(status: StatusCode, kind: Option<&'static str>, body: String) -> Response {
    let mut reply = Response::new(Body::from(body));
    *reply.status_mut() = status;
    if let Some(kind) = kind {
        reply.headers_mut().insert(CONTENT_TYPE, HeaderValue::from_static(kind));
    }
    reply
}

/// A reply of JSON, written by the package's own writer.
fn reply(status: StatusCode, j: &json::Value) -> Response {
    replied(status, Some(JSON), j.text())
}

/// What is wrong with a request: its kind, where it is, and a sentence.
fn problem(status: StatusCode, kind: &str, place: &[&str], message: &str) -> Response {
    let place = json::Value::Arr(place.iter().map(|part| json::Value::str(part)).collect());
    let one = json::object(vec![("type", json::Value::str(kind)), ("loc", place), ("msg", json::Value::str(message))]);
    reply(status, &json::object(vec![("detail", json::Value::Arr(vec![one]))]))
}

/// What a path the router doesn't have, or a method a path doesn't take, is told.
fn told(status: StatusCode, message: &str) -> Response {
    reply(status, &json::object(vec![("detail", json::Value::str(message))]))
}

async fn not_found() -> Response {
    told(StatusCode::NOT_FOUND, "Not Found")
}

async fn not_allowed() -> Response {
    told(StatusCode::METHOD_NOT_ALLOWED, "Method Not Allowed")
}

async fn description() -> Response {
    replied(StatusCode::OK, Some(JSON), OPENAPI.to_string())
}

/// A header's text, in small letters. One that isn't there, or isn't text, is empty.
fn header(headers: &HeaderMap, name: HeaderName) -> String {
    headers.get(name).and_then(|value| value.to_str().ok()).unwrap_or("").to_ascii_lowercase()
}

/// What was sent, or the reply that says the body couldn't be read: it is larger than the router takes, or it
/// stopped short.
fn sent(headers: &HeaderMap, query: Option<String>, body: Result<Bytes, BytesRejection>) -> Result<Sent, Response> {
    let body = match body {
        Ok(body) => body,
        Err(refused) => return Err(problem(refused.status(), "body", &["body"], &refused.body_text())),
    };
    let kind = header(headers, CONTENT_TYPE).split(';').next().unwrap_or("").trim().to_string();
    Ok(Sent { kind, accept: header(headers, ACCEPT), query: query.unwrap_or_default(), body })
}

/// Whether the reply is plain text. The Accept header decides when it names one of text and JSON. When it names
/// neither or both, the reply is in the request's own content type.
fn wants_text(sent: &Sent) -> bool {
    let named: Vec<&str> = sent.accept.split(',').map(|part| part.split(';').next().unwrap_or("").trim()).collect();
    let text = named.iter().any(|kind| *kind == TEXT || *kind == "text/*");
    let structured = named.iter().any(|kind| *kind == JSON || *kind == "application/*");
    if text != structured {
        text
    } else {
        sent.kind == TEXT
    }
}

/// A part of a query as its text: `+` is a space, and `%` with two hex digits is a byte. Bytes that aren't UTF-8
/// become U+FFFD.
fn unquoted(part: &str) -> String {
    let hex = |byte: u8| (byte as char).to_digit(16).map(|digit| digit as u8);
    let bytes = part.as_bytes();
    let mut found: Vec<u8> = Vec::with_capacity(bytes.len());
    let mut at = 0;
    while let Some(byte) = bytes.get(at).copied() {
        let pair = if byte == b'%' {
            match (bytes.get(at + 1).copied().and_then(hex), bytes.get(at + 2).copied().and_then(hex)) {
                (Some(high), Some(low)) => Some(high * 16 + low),
                _ => None,
            }
        } else {
            None
        };
        match pair {
            Some(byte) => {
                found.push(byte);
                at += 3;
            }
            None => {
                found.push(if byte == b'+' { b' ' } else { byte });
                at += 1;
            }
        }
    }
    String::from_utf8_lossy(&found).into_owned()
}

/// A query parameter's text, where the query has it. The last one of a name is the one taken.
fn parameter(query: &str, name: &str) -> Option<String> {
    let mut found = None;
    for pair in query.split('&').filter(|pair| !pair.is_empty()) {
        let (key, value) = pair.split_once('=').unwrap_or((pair, ""));
        if unquoted(key) == name {
            found = Some(unquoted(value));
        }
    }
    found
}

fn decoded(data: &[u8]) -> Result<&str, Response> {
    std::str::from_utf8(data).map_err(|why| problem(StatusCode::UNPROCESSABLE_ENTITY, "string_unicode", &["body"], &format!("the body isn't UTF-8: {}", why)))
}

fn parsed(text: &str, place: &[&str]) -> Result<json::Value, Response> {
    json::parse(text)
        .map_err(|why| problem(StatusCode::UNPROCESSABLE_ENTITY, "json_invalid", place, &format!("it isn't JSON the flow can read: {}", why)))
}

/// The flow's input as JSON, from a body of JSON, or from a body of plain text and the query.
fn input(shape: &Shape, sent: &Sent) -> Result<json::Value, Response> {
    if sent.kind == JSON {
        return parsed(decoded(&sent.body)?, &["body"]);
    }
    if let (true, Some(content)) = (sent.kind == TEXT, shape.content) {
        let text = decoded(&sent.body)?;
        let mut fields = std::collections::BTreeMap::new();
        for field in shape.query {
            let value = match parameter(&sent.query, field.name) {
                Some(text) if field.as_json => parsed(&text, &["query", field.name])?,
                Some(text) => json::Value::Str(text),
                None if field.required => return Err(problem(StatusCode::UNPROCESSABLE_ENTITY, "missing", &["query", field.name], "Field required")),
                // A field that needn't be given is null without its parameter.
                None => json::Value::Null,
            };
            fields.insert(field.name.to_string(), value);
        }
        // One final newline is the sender's, as a shell's echo adds one.
        fields.insert(content.to_string(), json::Value::str(text.strip_suffix('\n').unwrap_or(text)));
        return Ok(json::Value::Obj(fields));
    }
    let takes = if shape.content.is_some() { "application/json or text/plain" } else { JSON };
    let kind = if sent.kind.is_empty() { "not said" } else { sent.kind.as_str() };
    let message = format!("the operation takes {}, and this is {}", takes, kind);
    Err(problem(StatusCode::UNSUPPORTED_MEDIA_TYPE, "content_type", &["header", "content-type"], &message))
}

/// How the run rested, as a reply. A quiet handoff has nothing to say: it is an acknowledgement.
fn finish(shape: &Shape, rest: &Rest, as_text: bool) -> Response {
    match rest {
        Rest::HandedOff { flow, node, .. } if shape.quiet.contains(&(*flow, *node)) => replied(StatusCode::NO_CONTENT, None, String::new()),
        Rest::Ended { case, .. } => {
            let j = rest.to_json();
            if shape.fails.contains(case) {
                return reply(StatusCode::BAD_REQUEST, &j);
            }
            let field = if as_text { shape.plain.iter().find(|(ending, _)| ending == case).map(|(_, field)| *field) } else { None };
            match field.and_then(|field| j.get("value")?.get(field)?.as_str()) {
                Some(plain) => replied(StatusCode::OK, Some("text/plain; charset=utf-8"), plain.to_string()),
                None => reply(StatusCode::OK, &j),
            }
        }
        Rest::HandedOff { .. } | Rest::Waiting { .. } => reply(StatusCode::ACCEPTED, &rest.to_json()),
        _ => reply(StatusCode::NOT_IMPLEMENTED, &rest.to_json()),
    }
}

/// Reads the flow's input from what was sent, runs the flow through the library, and replies with how it rested.
fn serve(shape: &Shape, sent: &Sent, run: Run) -> Response {
    let j = match input(shape, sent) {
        Ok(j) => j,
        Err(refused) => return refused,
    };
    match run(&j) {
        Err(why) => problem(StatusCode::UNPROCESSABLE_ENTITY, "value_error", &["body"], &why),
        Ok(Err(lack @ Fault::NoBody { .. })) => problem(StatusCode::NOT_IMPLEMENTED, "not_implemented", &[], &lack.to_string()),
        Ok(Err(broken)) => problem(StatusCode::UNPROCESSABLE_ENTITY, "value_error", &["body"], &broken.to_string()),
        Ok(Ok(rest)) => finish(shape, &rest, wants_text(sent)),
    }
}

/// Runs a request's work where it may block: a flow is computed, and a body may wait for whatever it calls. Work that
/// panics, as a body someone wrote might, is a 500, and the server goes on.
async fn blocking(work: impl FnOnce() -> Response + Send + 'static) -> Response {
    match tokio::task::spawn_blocking(work).await {
        Ok(reply) => reply,
        Err(_) => problem(StatusCode::INTERNAL_SERVER_ERROR, "internal", &[], "the run stopped without resting"),
    }
}
