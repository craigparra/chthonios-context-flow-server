import Tests.Binding
import Emit.Rs.Vocabulary
open Tests Flow

/-! Rust as a binding's reader sees it: the directions of `flow-bind-rs`, and Rust's rule for a package's name. -/
namespace Tests.RsVocabulary
open Tests.Binding (term)
open Lean (Json)

def rs (name slot : String) : Json := term s!"flow-bind-rs:{name}" slot "determined"

def profile (fields : List (String × Json) := []) : Json :=
  Json.mkObj ([("name", .str "rust-library"), ("language", rs "rust-2021" "language"),
    ("component", term "flow-bind:library" "component" "determined")] ++ fields)

def binding (prof : Json := profile) (package : String := "fading-echo") : Json :=
  Json.mkObj [("binding", .str "echo-rust"), ("flow", .str "echo-text"), ("package", .str package), ("profile", prof)]

def read (j : Json) : Except String Emit.Binding := Emit.Binding.read "x.json" (some j)

def run : IO Unit := do
  let v := Emit.Rs.vocabulary
  expectEq "Rust's rows are its determined directions, each with its slot" (v.rows.map (fun r => (r.term, r.slot, r.interface)))
    [("flow-bind-rs:axum", "api", none), ("flow-bind-rs:cargo", "layout", none), ("flow-bind-rs:cargo-test", "tests", none),
     ("flow-bind-rs:chrono-tz-earlier-instant", "provides", none), ("flow-bind-rs:chrono-tz-later-instant", "provides", none),
     ("flow-bind-rs:clap", "command", none), ("flow-bind-rs:flate2-crate", "provides", none), ("flow-bind-rs:regex-crate", "provides", none),
     ("flow-bind-rs:rust-2021", "language", none), ("flow-bind-rs:rust-api-guidelines", "naming", none),
     ("flow-bind-rs:sha2-crate", "provides", none), ("flow-bind-rs:standard-library", "provides", none),
     ("flow-bind-rs:token-mutation", "mutation", none)]
  expectEq "it is the vocabulary of its language direction" ((Emit.vocabularyOf "flow-bind-rs:rust-2021").map (·.group)) (some "flow-bind-rs")
  let b := (read binding).toOption
  expectEq "a profile that names no naming, layout or tests takes Rust's standard ones"
    (b.map (fun b => (b.profile.naming.term, b.profile.layout.term, b.profile.tests.term)))
    (some ("flow-bind-rs:rust-api-guidelines", "flow-bind-rs:cargo", "flow-bind-rs:cargo-test"))
  expectEq "an interface a profile doesn't list takes the direction of what answers it, or is supplied"
    (b.map (fun b => ["float.add", "regex.matches", "regex.replace", "hash.sha256", "compress.inflate", "zone.to_local", "zone.to_instant",
      "locale.compare", "my.thing"].map (fun i => (b.answers i).term)))
    (some ["flow-bind-rs:standard-library", "flow-bind-rs:regex-crate", "flow-bind-rs:regex-crate", "flow-bind-rs:sha2-crate",
      "flow-bind-rs:flate2-crate", "flow-bind-rs:chrono-tz-earlier-instant", "flow-bind-rs:chrono-tz-earlier-instant",
      "flow-bind:supplied", "flow-bind:supplied"])
  expectEq "Rust's directions answer what Python's library does" v.libraryAnswers
    ["compress.deflate", "compress.inflate", "float.add", "float.div", "float.mul", "float.of_decimal", "float.sqrt",
     "float.sub", "float.to_decimal", "hash.sha256", "regex.matches", "regex.replace", "zone.to_instant", "zone.to_local"]
  -- A package's name
  expectEq "a name in capitals, a reserved word, an empty name and one that starts with a digit are refused"
    (["Fading-Echo", "match", "", "9lives", "self", "regex", "num_bigint", "a b", "clap", "axum", "tokio", "tower", "http-body-util"].map
      (fun p => (v.refusesPackage p).isSome))
    [true, true, true, true, true, true, true, true, true, true, true, true, true]
  expectEq "the nine packages' names pass"
    (["fading-echo", "shapes", "ops", "corpus-check", "order", "loan-approval", "label", "zones", "zones_later"].filter (fun p => (v.refusesPackage p).isSome)) []
  expectError "the refusal says the rule" (read (binding profile "Fading-Echo")) ["Fading-Echo", "Rust", "small letters", "starting with a letter"]
  expectEq "a flow file's name gives a package's, when no binding does" (["Fading Echo", "corpus_check", "9lives"].map v.packageFor)
    ["fading-echo", "corpus-check", "n9lives"]
  -- Another language's terms
  for (field, slot, name) in [("naming", "naming", "pep-8"), ("layout", "layout", "src-layout"), ("tests", "tests", "unittest")] do
    expectError s!"a term of flow-bind-py is refused as a Rust profile's {field}"
      (read (binding (profile [(field, term s!"flow-bind-py:{name}" slot "determined")]))) [s!"flow-bind-py:{name}", "flow-bind-rs"]
  expectError "and as what answers an interface"
    (read (binding (profile [("provides", Json.mkObj [("regex.matches", term "flow-bind-py:standard-library" "provides" "determined")])])))
    ["flow-bind-py:standard-library", "flow-bind-rs"]
  expectError "and as a body's direction"
    (read (binding (profile [("bodies", .arr #[term "flow-bind-py:no-network" "body" "instructed"])]))) ["flow-bind-py:no-network", "flow-bind-rs"]
  -- The command and the API
  let op := Json.mkObj [("flow", .str "echo-text")]
  let interface := fun (kind name : String) => Json.mkObj [("kind", .str kind), ("name", .str name), ("operations", .arr #[op])]
  let bound := fun (fields : List (String × Json)) (interfaces : List Json) =>
    read (Json.mkObj [("binding", .str "echo-rust"), ("flow", .str "echo-text"), ("package", .str "fading-echo"),
      ("profile", profile fields), ("interfaces", .arr interfaces.toArray)])
  let both := [("command", rs "clap" "command"), ("api", rs "axum" "api")]
  expectEq "a profile takes clap for its command and axum for its API"
    ((read (binding (profile both))).toOption.map (fun b => (b.profile.command.map (·.term), b.profile.api.map (·.term))))
    (some (some "flow-bind-rs:clap", some "flow-bind-rs:axum"))
  expectEq "and a binding with both directions has its command and its API"
    ((bound both [interface "command" "fading-echo", interface "api" "Fading echo"]).toOption.map (fun b => b.interfaces.map (·.kind)))
    (some ["command", "api"])
  expectError "a binding with a command and no command direction is refused"
    (bound [("api", rs "axum" "api")] [interface "command" "fading-echo"]) ["the command fading-echo", "rust-library", "no command direction"]
  expectError "a binding with an API and no api direction is refused"
    (bound [("command", rs "clap" "command")] [interface "api" "Fading echo"]) ["the API Fading echo", "rust-library", "no api direction"]
  expectError "clap is no direction for an API"
    (read (binding (profile [("api", rs "clap" "api")]))) ["flow-bind-rs:clap", "command", "api"]
  expectError "and axum is none for a command"
    (read (binding (profile [("command", rs "axum" "command")]))) ["flow-bind-rs:axum", "api", "command"]
  expectError "a direction of a slot the profile doesn't give it in is refused"
    (read (binding (profile [("command", rs "cargo" "command")]))) ["flow-bind-rs:cargo", "layout", "command"]
  expectError "Python's command direction is refused as a Rust profile's"
    (read (binding (profile [("command", term "flow-bind-py:argparse" "command" "determined")]))) ["flow-bind-py:argparse", "flow-bind-rs"]
  expectError "and Python's API direction"
    (read (binding (profile [("api", term "flow-bind-py:fastapi" "api" "determined")]))) ["flow-bind-py:fastapi", "flow-bind-rs"]
  expectError "and JavaScript's"
    (read (binding (profile [("command", term "flow-bind-js:node-22" "command" "determined")]))) ["flow-bind-js:node-22", "flow-bind-rs"]
  expectError "an instructed direction decides no command"
    (read (binding (profile [("command", term "flow-bind-rs:my-own" "command" "instructed")]))) ["flow-bind-rs:my-own", "instructed", "command"]
  -- What can't answer an interface
  let provides := fun (i name : String) => read (binding (profile [("provides", Json.mkObj [(i, rs name "provides")])]))
  expectError "the standard library answers only floats" (provides "regex.matches" "standard-library")
    ["flow-bind-rs:standard-library", "regex.matches", "flow-bind-rs:regex-crate"]
  expectError "a crate answers only its own interfaces" (provides "hash.sha256" "regex-crate")
    ["flow-bind-rs:regex-crate", "hash.sha256", "flow-bind-rs:sha2-crate"]
  expectError "and an interface nothing answers can only be supplied" (provides "locale.compare" "flate2-crate")
    ["flow-bind-rs:flate2-crate", "locale.compare", "flow-bind:supplied"]
  check "each takes its own, and either zone direction answers both zone interfaces"
    ((provides "regex.replace" "regex-crate").isOk && (provides "float.sqrt" "standard-library").isOk && (provides "hash.sha256" "sha2-crate").isOk
      && (provides "compress.deflate" "flate2-crate").isOk && (provides "zone.to_local" "chrono-tz-later-instant").isOk
      && (provides "zone.to_instant" "chrono-tz-later-instant").isOk && (provides "zone.to_instant" "chrono-tz-earlier-instant").isOk)

end Tests.RsVocabulary
