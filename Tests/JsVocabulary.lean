import Tests.Harness
import Emit.Binding
import Emit.Js.Vocabulary
/-! JavaScript as the binding's reader has it: the rows of `flow-bind-js`, its standard profile, and a package's name. -/
namespace Tests.JsVocabulary
open Lean (Json)
open Tests

def term (t slot mode : String) (interface : Option String := none) : Json :=
  Json.mkObj ([("term", .str t), ("slot", .str slot), ("mode", .str mode), ("label", .str ""), ("comment", .str "")]
    ++ (match interface with | some i => [("interface", .str i)] | none => []))
def js (name slot : String) (interface : Option String := none) : Json := term s!"flow-bind-js:{name}" slot "determined" interface

def profile (fields : List (String × Json) := []) : Json :=
  Json.mkObj ([("name", .str "javascript-library"), ("language", js "node-22" "language"),
    ("component", term "flow-bind:library" "component" "determined")] ++ fields)

def binding (prof : Json := profile) (package : String := "fading-echo") : Json :=
  Json.mkObj [("binding", .str "echo-javascript"), ("flow", .str "echo-text"), ("package", .str package), ("profile", prof)]

def read (j : Json) : Except String Emit.Binding := Emit.Binding.read "x.json" (some j)

def run : IO Unit := do
  let v := Emit.Js.vocabulary
  expectEq "JavaScript's rows are its determined directions, each with its slot" (v.rows.map (fun r => (r.term, r.slot, r.interface)))
    [("flow-bind-js:acorn-mutation", "mutation", none), ("flow-bind-js:camel-case", "naming", none), ("flow-bind-js:earlier-instant", "provides", some "zone.to_instant"),
     ("flow-bind-js:express", "api", none), ("flow-bind-js:hono", "api", none),
     ("flow-bind-js:later-instant", "provides", some "zone.to_instant"), ("flow-bind-js:node-22", "language", none),
     ("flow-bind-js:node-test", "tests", none), ("flow-bind-js:package-exports", "layout", none),
     ("flow-bind-js:parse-args", "command", none), ("flow-bind-js:runtime", "provides", none)]
  expectEq "its language, its group and its word" (v.language, v.group, v.word) ("flow-bind-js:node-22", "flow-bind-js", "javascript")
  expectEq "it is the vocabulary registered for its language" ((Emit.vocabularyOf "flow-bind-js:node-22").map (·.rows.length)) (some 11)
  let b := (read binding).toOption
  expectEq "a profile that names no naming, layout or tests takes the standard ones"
    (b.map (fun b => (b.profile.naming.term, b.profile.layout.term, b.profile.tests.term)))
    (some ("flow-bind-js:camel-case", "flow-bind-js:package-exports", "flow-bind-js:node-test"))
  expectEq "an interface the profile doesn't list takes the runtime where it answers, and is supplied where it doesn't"
    (b.map (fun b => ["regex.matches", "hash.sha256", "zone.to_instant", "locale.compare", "my.thing"].map (fun i => (b.answers i).term)))
    (some ["flow-bind-js:runtime", "flow-bind-js:runtime", "flow-bind-js:earlier-instant", "flow-bind:supplied", "flow-bind:supplied"])
  expectError "the runtime on an interface it can't answer"
    (read (binding (profile [("provides", Json.mkObj [("locale.compare", js "runtime" "provides")])]))) ["locale.compare", "flow-bind-js:runtime", "flow-bind:supplied"]
  expectError "the runtime on zone.to_instant, which doesn't say which instant"
    (read (binding (profile [("provides", Json.mkObj [("zone.to_instant", js "runtime" "provides")])]))) ["zone.to_instant", "flow-bind-js:earlier-instant"]
  -- A package's name
  expectEq "a name in capitals, a reserved word, an empty name and a module of Node's own are refused"
    (["Fading-Echo", "class", "", "fs", "9lives", "fading echo", "@scope/echo"].map (fun p => (v.refusesPackage p).isSome))
    [true, true, true, true, true, true, true]
  expectEq "the nine packages' names pass"
    (["fading-echo", "shapes", "corpus-check", "ops", "order", "loan-approval", "label", "zones", "zones-later"].filter (fun p => (v.refusesPackage p).isSome)) []
  expectError "and the binding's reader says the rule" (read (binding profile "Fading_Echo")) ["Fading_Echo", "small letters"]
  expectEq "a flow file's name as a package's" (["fading-echo", "LoanApproval", "corpus_check", "9lives"].map v.packageFor)
    ["fading-echo", "loan-approval", "corpus-check", "n9lives"]
  -- Another language's directions
  for (slot, field) in [("naming", "pep-8"), ("layout", "src-layout"), ("tests", "unittest")] do
    expectError s!"a term of flow-bind-py in {slot} of a JavaScript profile is refused"
      (read (binding (profile [(slot, term s!"flow-bind-py:{field}" slot "determined")]))) [s!"flow-bind-py:{field}", "flow-bind-js"]
  expectError "and so is Python's library for an interface"
    (read (binding (profile [("provides", Json.mkObj [("regex.matches", term "flow-bind-py:standard-library" "provides" "determined")])])))
    ["flow-bind-py:standard-library"]
  expectError "and Python's direction for a body"
    (read (binding (profile [("bodies", .arr #[term "flow-bind-py:no-network" "body" "instructed"])]))) ["flow-bind-py:no-network"]
  -- The command and the API
  let op := Json.mkObj [("flow", .str "echo-text")]
  let command := Json.mkObj [("kind", .str "command"), ("name", .str "fading-echo"), ("operations", .arr #[op])]
  let api := Json.mkObj [("kind", .str "api"), ("name", .str "Fading echo"), ("operations", .arr #[op])]
  let withInterfaces := fun (prof : Json) (interfaces : List Json) => (binding prof).setObjVal! "interfaces" (.arr interfaces.toArray)
  expectEq "a profile takes parse-args for its command, and express or hono for its API"
    ((["express", "hono"].map (fun a => (read (binding (profile [("command", js "parse-args" "command"), ("api", js a "api")]))).toOption.map (fun b =>
      (b.profile.command.map (·.term), b.profile.api.map (·.term))))))
    [some (some "flow-bind-js:parse-args", some "flow-bind-js:express"), some (some "flow-bind-js:parse-args", some "flow-bind-js:hono")]
  check "a binding with a command and a command direction is read"
    ((read (withInterfaces (profile [("command", js "parse-args" "command")]) [command])).isOk)
  check "and one with an API and an api direction"
    ((read (withInterfaces (profile [("api", js "hono" "api")]) [api])).isOk)
  expectError "a binding with a command and no command direction is refused"
    (read (withInterfaces (profile [("api", js "express" "api")]) [command])) ["fading-echo", "command direction"]
  expectError "a binding with an API and no api direction is refused"
    (read (withInterfaces (profile [("command", js "parse-args" "command")]) [api])) ["Fading echo", "api direction"]
  expectError "an api direction as the command is refused" (read (binding (profile [("command", js "express" "api")]))) ["flow-bind-js:express"]
  expectError "and so is one in the command's field that says it is a command" (read (binding (profile [("command", js "hono" "command")]))) ["flow-bind-js:hono"]
  expectError "the command direction as the API is refused" (read (binding (profile [("api", js "parse-args" "command")]))) ["flow-bind-js:parse-args"]
  expectError "and a naming direction as the API" (read (binding (profile [("api", js "camel-case" "api")]))) ["flow-bind-js:camel-case"]
  expectError "Python's command direction in a JavaScript profile is refused"
    (read (binding (profile [("command", term "flow-bind-py:argparse" "command" "determined")]))) ["flow-bind-py:argparse", "flow-bind-js"]
  expectError "and Python's API direction"
    (read (binding (profile [("api", term "flow-bind-py:fastapi" "api" "determined")]))) ["flow-bind-py:fastapi", "flow-bind-js"]
  expectError "an instructed direction can't be the command" (read (binding (profile [("command", term "flow-bind-js:parse-args" "command" "instructed")]))) ["command"]

end Tests.JsVocabulary
