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
/// field as plain text, the rest as JSON, or nothing.
fn check(case: &json::Value) -> Result<(), String> {
    let mut target = part(case, "path").as_str().unwrap_or("/").to_string();
    if let json::Value::Obj(query) = part(case, "query") {
        let pairs: Vec<String> = query.iter().map(|(name, value)| format!("{}={}", quoted(name), quoted(value.as_str().unwrap_or("")))).collect();
        if !pairs.is_empty() {
            target = format!("{}?{}", target, pairs.join("&"));
        }
    }
    let mut headers = vec![("content-type", part(case, "contentType").as_str().unwrap_or(""))];
    if let Some(accept) = part(case, "accept").as_str() {
        headers.push(("accept", accept));
    }
    let reply = send("POST", &target, &headers, part(case, "body").as_str().unwrap_or("").as_bytes());
    if part(case, "status").text() != reply.status.to_string() {
        return Err(format!("the status is {}, not {}: {}", reply.status, part(case, "status").text(), reply.text()));
    }
    if let Some(plain) = part(case, "plain").as_str() {
        if reply.kind.as_deref().map(|kind| kind.split(';').next().unwrap_or("")) != Some("text/plain") {
            return Err(format!("the content type is {:?}, not text/plain", reply.kind));
        }
        if reply.body != plain.as_bytes() {
            return Err(format!("the body is {:?}, not {:?}", reply.text(), plain));
        }
        Ok(())
    } else if let Some(want) = case.get("json") {
        if reply.kind.as_deref() != Some("application/json") {
            return Err(format!("the content type is {:?}, not application/json", reply.kind));
        }
        same("the body", &json::parse(&reply.text())?, want)
    } else if reply.body.is_empty() {
        Ok(())
    } else {
        Err(format!("the body is {:?}, and should be empty", reply.text()))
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
        // The route is there: a request with no content type reaches it, and is told what it takes.
        assert_eq!(send("POST", path, &[], b"").status, 415, "POST {}", path);
    }
    let lost = send("GET", "/no-such-path-as-this", &[], b"");
    assert_eq!((lost.status, lost.json().text()), (404, "{\"detail\":\"Not Found\"}".to_string()));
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
        // A body that is no JSON, or isn't UTF-8, and a number with a huge exponent, which is refused unread.
        let bodies: [(&[u8], &str, &str); 5] = [(b"{", "json_invalid", ""), (b"\xff", "string_unicode", "UTF-8"), (b"", "json_invalid", ""),
            (b"{} {}", "json_invalid", ""), (b"[1e2000000]", "json_invalid", "exponent")];
        for (body, kind, word) in bodies {
            for content in ["application/json", "application/json; charset=utf-8", "Application/JSON"] {
                let reply = send("POST", path, &[("content-type", content)], body);
                assert_eq!(reply.status, 422, "{} with {:?}: {}", path, String::from_utf8_lossy(body), reply.text());
                let (found, place, message) = reply.problem();
                assert_eq!((found.as_str(), place.as_str()), (kind, "[\"body\"]"), "{}", message);
                assert!(!message.is_empty() && message.contains(word), "{}", message);
            }
        }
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

/// A run Lean made with answers the tests' router hasn't: sent its input, the API still replies as an API does.
/// Where the run reaches a body nobody has written, the reply is a 501 that names the node.
fn unanswered(path: &str, case: &json::Value) -> Result<(), String> {
    let reply = send("POST", path, &[("content-type", "application/json")], part(case, "in").text().as_bytes());
    match reply.status {
        204 if reply.body.is_empty() => Ok(()),
        200 | 202 | 400 | 422 => {
            reply.json();
            Ok(())
        }
        501 => {
            let j = reply.json();
            if j.get("detail").is_none() {
                return Ok(()); // the run rests where nothing answers, and the body is the rest
            }
            let (kind, place, message) = reply.problem();
            if kind == "not_implemented" && place == "[]" && message.ends_with(" has no body yet") {
                Ok(())
            } else {
                Err(format!("a 501 that says {}", reply.text()))
            }
        }
        other => Err(format!("the status is {}: {}", other, reply.text())),
    }
}
