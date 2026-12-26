/// A reply: its status, its content type and its body.
struct Reply {
    status: u16,
    kind: Option<String>,
    body: Vec<u8>,
}

impl Reply {
    fn text(&self) -> String {
        String::from_utf8_lossy(&self.body).into_owned()
    }

    /// The body as JSON, which every reply but plain text and an empty one is.
    fn json(&self) -> json::Value {
        assert_eq!(self.kind.as_deref(), Some("application/json"), "{}", self.text());
        json::parse(&self.text()).unwrap_or_else(|why| panic!("the body isn't JSON: {}: {}", why, self.text()))
    }

    /// The first thing a refusal says is wrong: its kind, where it is, and its sentence.
    fn problem(&self) -> (String, String, String) {
        let j = self.json();
        let first = part(&j, "detail").as_array().and_then(|all| all.first()).cloned().unwrap_or(json::Value::Null);
        let word = |name: &str| part(&first, name).as_str().unwrap_or("").to_string();
        (word("type"), part(&first, "loc").text(), word("msg"))
    }
}

/// Sends one request to the router, in this process.
fn send(method: &str, target: &str, headers: &[(&str, &str)], body: &[u8]) -> Reply {
    let mut request = Request::builder().method(method).uri(target);
    for (name, value) in headers {
        request = request.header(*name, *value);
    }
    let request = request.body(Body::from(body.to_vec())).expect("a request the test wrote");
    let runtime = tokio::runtime::Builder::new_current_thread().build().expect("a runtime on the test's own thread");
    runtime.block_on(async {
        let response = match router().oneshot(request).await {
            Ok(response) => response,
            Err(never) => match never {},
        };
        let status = response.status().as_u16();
        let kind = response.headers().get("content-type").and_then(|value| value.to_str().ok()).map(|value| value.to_string());
        let body = response.into_body().collect().await.expect("the reply's body").to_bytes().to_vec();
        Reply { status, kind, body }
    })
}

/// Text as a part of a query: every byte but a letter, a digit, `-`, `.`, `_` and `~` is `%` and two hex digits.
fn quoted(text: &str) -> String {
    text.bytes().map(|byte| if byte.is_ascii_alphanumeric() || b"-._~".contains(&byte) { (byte as char).to_string() } else { format!("%{:02X}", byte) }).collect()
}

/// One case: the request is sent, and the reply must have the case's status and what it holds: an ending's plain
/// field as plain text, the rest as JSON, or nothing. The same request written another way has the same reply:
/// a space in the query as `+`, a parameter given twice, where the last is the one taken, and a body of plain text
/// with one final newline, which is the sender's and is dropped.
fn check(case: &json::Value) -> Result<(), String> {
    let path = part(case, "path").as_str().unwrap_or("/");
    let query: Vec<(String, String)> = match part(case, "query") {
        json::Value::Obj(query) => query.iter().map(|(name, value)| (quoted(name), quoted(value.as_str().unwrap_or("")))).collect(),
        _ => Vec::new(),
    };
    let target = |pairs: Vec<String>| if pairs.is_empty() { path.to_string() } else { format!("{}?{}", path, pairs.join("&")) };
    let body = part(case, "body").as_str().unwrap_or("");
    let kind = part(case, "contentType").as_str().unwrap_or("");
    held(case, "as it is written", &target(query.iter().map(|(name, value)| format!("{}={}", name, value)).collect()), body)?;
    if !query.is_empty() {
        held(case, "with + for a space", &target(query.iter().map(|(name, value)| format!("{}={}", name, value.replace("%20", "+"))).collect()), body)?;
        held(case, "with each parameter given twice", &target(query.iter().map(|(name, value)| format!("{}=0&{}={}", name, name, value)).collect()), body)?;
    }
    if kind == "text/plain" && !body.ends_with('\n') {
        held(case, "with one final newline", &target(query.iter().map(|(name, value)| format!("{}={}", name, value)).collect()), &format!("{}\n", body))?;
    }
    Ok(())
}

/// Sends a case's request to `target` with `body`, and holds the reply to the case.
fn held(case: &json::Value, how: &str, target: &str, body: &str) -> Result<(), String> {
    let mut headers = vec![("content-type", part(case, "contentType").as_str().unwrap_or(""))];
    if let Some(accept) = part(case, "accept").as_str() {
        headers.push(("accept", accept));
    }
    let reply = send("POST", target, &headers, body.as_bytes());
    if part(case, "status").text() != reply.status.to_string() {
        return Err(format!("{}: the status is {}, not {}: {}", how, reply.status, part(case, "status").text(), reply.text()));
    }
    if let Some(plain) = part(case, "plain").as_str() {
        if reply.kind.as_deref().map(|kind| kind.split(';').next().unwrap_or("")) != Some("text/plain") {
            return Err(format!("{}: the content type is {:?}, not text/plain", how, reply.kind));
        }
        if reply.body != plain.as_bytes() {
            return Err(format!("{}: the body is {:?}, not {:?}", how, reply.text(), plain));
        }
        Ok(())
    } else if let Some(want) = case.get("json") {
        if reply.kind.as_deref() != Some("application/json") {
            return Err(format!("{}: the content type is {:?}, not application/json", how, reply.kind));
        }
        same(&format!("{}: the body", how), &json::parse(&reply.text())?, want)
    } else if reply.body.is_empty() {
        Ok(())
    } else {
        Err(format!("{}: the body is {:?}, and should be empty", how, reply.text()))
    }
}

/// The description served is the one generated, and each path it has is a route that takes `POST`, with its
/// operation's name. `operations` is each path with its function.
fn described(operations: &[(&str, &str)]) {
    let reply = send("GET", "/openapi.json", &[], b"");
    assert_eq!((reply.status, reply.kind.as_deref()), (200, Some("application/json")));
    assert!(reply.body == api::OPENAPI.as_bytes(), "the description served isn't the one generated");
    let document = reply.json();
    let paths = match part(&document, "paths") {
        json::Value::Obj(paths) => paths.clone(),
        other => panic!("the description's paths are {}", other.text()),
    };
    let mut routed: Vec<&str> = operations.iter().map(|(path, _)| *path).collect();
    routed.sort();
    assert_eq!(paths.keys().map(|path| path.as_str()).collect::<Vec<&str>>(), routed, "the paths described are the routes");
    for (path, function) in operations {
        let item = paths.get(*path).cloned().unwrap_or(json::Value::Null);
        assert_eq!(part(part(&item, "post"), "operationId").as_str(), Some(*function), "{}", path);
        // The route is there: a request with no content type reaches it, and is told what it takes. So does one whose
        // path has a letter, a digit, `-`, `.`, `_` or `~` written as `%` and two hex digits, which is the same path.
        assert_eq!(send("POST", path, &[], b"").status, 415, "POST {}", path);
        let encoded: String = path.chars().map(|c| if c.is_ascii_alphanumeric() || "-._~".contains(c) { format!("%{:02x}", c as u32) } else { c.to_string() }).collect();
        assert_eq!(send("POST", &encoded, &[], b"").status, 415, "POST {}", encoded);
        if let (Some(last), Some(start)) = (path.chars().last().filter(|c| c.is_ascii_alphanumeric()), path.get(..path.len().saturating_sub(1))) {
            let one = format!("{}%{:02X}", start, last as u32);
            assert_eq!(send("POST", &one, &[], b"").status, 415, "POST {}", one);
            assert_eq!(send("GET", &one, &[], b"").status, 405, "GET {}", one);
        }
    }
    let again = send("GET", "/openapi%2Ejson", &[], b"");
    assert!(again.status == 200 && again.body == api::OPENAPI.as_bytes(), "GET /openapi%2Ejson");
    let lost = send("GET", "/no-such-path-as-this", &[], b"");
    assert_eq!((lost.status, lost.json().text()), (404, "{\"detail\":\"Not Found\"}".to_string()));
}

/// What the API refuses, as Lean lists it in the API's fixture. Each refusal is sent as it is listed, with no
/// content type where that is null, and the reply must have the status listed. A fixture that lists no refusal fails.
fn listed(path: &str) {
    let file = common::fixture(path);
    let listed = part(&file, "refusals").as_array().cloned().unwrap_or_default();
    assert!(!listed.is_empty(), "{} lists no refusal", path);
    let mut failed = Vec::new();
    for case in listed.iter() {
        let word = |part_name: &str| part(case, part_name).as_str().unwrap_or("");
        let headers: Vec<(&str, &str)> = part(case, "contentType").as_str().iter().map(|kind| ("content-type", *kind)).collect();
        let reply = send(word("method"), word("path"), &headers, word("body").as_bytes());
        if part(case, "status").text() != reply.status.to_string() {
            failed.push(format!("{}, refusal {}: the status is {}, not {}: {}", path, word("name"), reply.status, part(case, "status").text(), reply.text()));
        }
    }
    assert!(failed.is_empty(), "\n{}\n", failed.join("\n"));
}

/// What every operation refuses. `operations` is each path with whether it takes plain text, and the query
/// parameters a request of plain text must give.
fn refused(operations: &[(&str, bool, &[&str])]) {
    for (path, takes_text, needed) in operations {
        // Plain text without a parameter the flow needs, and with one that is no JSON.
        if let Some(name) = needed.first() {
            let reply = send("POST", path, &[("content-type", "text/plain")], b"a");
            assert_eq!(reply.status, 422, "{} with no query: {}", path, reply.text());
            let (found, place, message) = reply.problem();
            assert_eq!((found, place, message), ("missing".to_string(), format!("[\"query\",{}]", json::Value::str(name).text()), "Field required".to_string()));
        }
        // A body of another content type, or of none.
        let mut kinds = vec![Some("application/x-www-form-urlencoded"), Some("text/html"), Some("application/jsonx"), None];
        if !takes_text {
            kinds.push(Some("text/plain"));
        }
        for kind in kinds {
            let headers: Vec<(&str, &str)> = kind.iter().map(|kind| ("content-type", *kind)).collect();
            let reply = send("POST", path, &headers, b"a=b");
            assert_eq!(reply.status, 415, "{} with {:?}: {}", path, kind, reply.text());
            let (found, place, message) = reply.problem();
            assert_eq!((found.as_str(), place.as_str()), ("content_type", "[\"header\",\"content-type\"]"), "{}", message);
            assert!(message.contains(kind.unwrap_or("not said")), "{}", message);
        }
        // A body that is no JSON, or isn't UTF-8, and numbers a request may not hold: an exponent of five digits or
        // more, and a whole number of more than 4,300 digits. They are refused before they are read.
        let long = format!("{{\"unread\":{}}}", "9".repeat(4301));
        let bodies: [(&[u8], &str, &str); 9] = [(b"{", "json_invalid", ""), (b"\xff", "string_unicode", "UTF-8"), (b"", "json_invalid", ""),
            (b"{} {}", "json_invalid", ""), (b"[1e2000000]", "json_invalid", "for a request"), (b"[1e10000]", "json_invalid", "for a request"),
            (b"{\"unread\":[2.5E-00001]}", "json_invalid", "for a request"), (b"[1e-10000]", "json_invalid", "for a request"),
            (long.as_bytes(), "json_invalid", "for a request")];
        for (body, kind, word) in bodies {
            for content in ["application/json", "application/json; charset=utf-8", "Application/JSON"] {
                let reply = send("POST", path, &[("content-type", content)], body);
                assert_eq!(reply.status, 422, "{} with {:?}: {}", path, String::from_utf8_lossy(body).chars().take(40).collect::<String>(), reply.text());
                let (found, place, message) = reply.problem();
                assert_eq!((found.as_str(), place.as_str()), (kind, "[\"body\"]"), "{}", message);
                assert!(!message.is_empty() && message.contains(word), "{}", message);
            }
        }
        // A number within a request's limits isn't refused for its size, and a number that isn't whole has no limit
        // of digits: it is as long as the text that gives it.
        let within = send("POST", path, &[("content-type", "application/json")], format!("[1e9999, {}, 0.{}, {}e0]", "9".repeat(4300), "9".repeat(5000), "9".repeat(5000)).as_bytes());
        assert!(!within.text().contains("for a request"), "{}", within.text());
        // A body at the size the router takes is read, and one byte more is refused unread: 413.
        let limit = 2 * 1024 * 1024;
        let most = send("POST", path, &[("content-type", "application/json")], &vec![b' '; limit]);
        assert_eq!((most.status, most.problem().0.as_str()), (422, "json_invalid"), "{} with {} bytes: {}", path, limit, most.text());
        let over = send("POST", path, &[("content-type", "application/json")], &vec![b' '; limit + 1]);
        assert_eq!((over.status, over.problem().0.as_str(), over.problem().1.as_str()), (413, "body", "[\"body\"]"), "{} with {} bytes: {}", path, limit + 1, over.text());
        // Another method.
        for method in ["GET", "PUT", "PATCH", "DELETE"] {
            let reply = send(method, path, &[("content-type", "application/json")], b"{}");
            assert_eq!((reply.status, reply.json().text()), (405, "{\"detail\":\"Method Not Allowed\"}".to_string()), "{} {}", method, path);
        }
        // A path that isn't the route's: with a slash after it, written or encoded, and in capitals.
        let tail: &str = path.get(1..).unwrap_or("");
        for wrong in [format!("{}/", path), format!("{}%2F", path), format!("/%2F{}", tail), format!("{}%2Fx", path), format!("/x{}", path), path.to_uppercase() + "X"] {
            let reply = send("POST", &wrong, &[("content-type", "application/json")], b"{}");
            assert_eq!((reply.status, reply.json().text()), (404, "{\"detail\":\"Not Found\"}".to_string()), "POST {}", wrong);
        }
    }
}

/// A run Lean made with answers the tests' router hasn't. `library` runs the same input through the library, with
/// the answers the router has, and the API must reply as that run went: where it reached a body nobody has written,
/// with exactly 501 and a problem that names the node; where it rested, with an API's status for a rest, and that rest.
fn unanswered(path: &str, case: &json::Value, library: &dyn Fn(&json::Value) -> Result<Result<Rest, Fault>, String>) -> Result<(), String> {
    let ran = library(part(case, "in")).map_err(|why| format!("the library doesn't read the input: {}", why))?;
    let reply = send("POST", path, &[("content-type", "application/json")], part(case, "in").text().as_bytes());
    match ran {
        Err(fault @ Fault::NoBody { .. }) => {
            let said = fault.to_string();
            if reply.status != 501 || reply.problem() != ("not_implemented".to_string(), "[]".to_string(), said.clone()) || !said.ends_with(" has no body yet") {
                return Err(format!("the library reached a body that isn't written ({}), and the reply is {}: {}", said, reply.status, reply.text()));
            }
            Ok(())
        }
        Err(fault) => {
            if reply.status == 422 && reply.problem() == ("value_error".to_string(), "[\"body\"]".to_string(), fault.to_string()) {
                Ok(())
            } else {
                Err(format!("the library stopped with {}, and the reply is {}: {}", fault, reply.status, reply.text()))
            }
        }
        Ok(rest) => {
            let quiet = reply.status == 204 && reply.body.is_empty();
            let written = [200, 202, 400, 501].contains(&reply.status) && reply.json().text() == rest.to_json().text();
            if quiet || written {
                Ok(())
            } else {
                Err(format!("the library rested with {}, and the reply is {}: {}", rest.to_json().text(), reply.status, reply.text()))
            }
        }
    }
}
