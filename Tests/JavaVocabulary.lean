import Tests.Harness
import Emit.Binding
import Emit.Java.Vocabulary
open Tests

/-! Java as a binding names it: the directions of `flow-bind-java`, and Java's rule for a package's name. -/
namespace Tests.JavaVocabulary
open Lean (Json)

def term (name slot mode : String) (interface : Option String := none) (comment : String := "Do it this way, and no other.") : Json :=
  Json.mkObj ([("term", .str name), ("slot", .str slot), ("mode", .str mode), ("label", .str name), ("comment", .str comment)]
    ++ (interface.map (fun i => [("interface", Json.str i)])).getD [])

def java (name slot : String) (interface : Option String := none) : Json := term s!"flow-bind-java:{name}" slot "determined" interface
def py (name slot : String) (mode : String := "determined") : Json := term s!"flow-bind-py:{name}" slot mode

def profile (fields : List (String × Json) := []) : Json :=
  let base : List (String × Json) := [("name", .str "java-library"), ("language", java "java-21" "language"),
    ("component", term "flow-bind:library" "component" "determined")]
  Json.mkObj (base.filter (fun (k, _) => !fields.any (·.1 == k)) ++ fields)

def binding (package : String := "flows.fadingecho") (prof : Json := profile) (interfaces : List Json := []) : Json :=
  Json.mkObj ([("binding", .str "echo-java"), ("flow", .str "echo-text"), ("package", .str package), ("profile", prof)]
    ++ (if interfaces.isEmpty then [] else [("interfaces", Json.arr interfaces.toArray)]))

/-- An interface of the echo: a command or an API that fronts `echo-text`. -/
def interface (kind name : String) : Json :=
  Json.mkObj [("kind", .str kind), ("name", .str name), ("operations", .arr #[Json.mkObj [("flow", .str "echo-text")]])]

def read (j : Json) : Except String Emit.Binding := Emit.Binding.read "x.json" (some j)

def run : IO Unit := do
  let v := Emit.Java.vocabulary
  expectEq "Java's rows are the determined directions of flow-bind-java, each with its slot"
    (v.rows.map (fun r => (r.term, r.slot, r.interface)))
    [("flow-bind-java:compiler-tree-mutation", "mutation", none),
     ("flow-bind-java:earlier-instant", "provides", some "zone.to_instant"), ("flow-bind-java:java-21", "language", none),
     ("flow-bind-java:java-conventions", "naming", none), ("flow-bind-java:junit-5", "tests", none),
     ("flow-bind-java:later-instant", "provides", some "zone.to_instant"), ("flow-bind-java:maven", "layout", none),
     ("flow-bind-java:picocli", "command", none), ("flow-bind-java:spring-boot", "api", none),
     ("flow-bind-java:standard-library", "provides", none)]
  expectEq "it is the vocabulary a binding finds by its language"
    ((Emit.vocabularyOf "flow-bind-java:java-21").map (fun v => (v.group, v.word, v.rows.length))) (some ("flow-bind-java", "java", 10))
  let b := (read binding).toOption
  expectEq "a profile that names no naming, layout or tests takes Java's standard ones"
    (b.map (fun b => (b.profile.naming.term, b.profile.layout.term, b.profile.tests.term)))
    (some ("flow-bind-java:java-conventions", "flow-bind-java:maven", "flow-bind-java:junit-5"))
  expectEq "and it is recorded as java" (b.map (fun b => b.vocabulary.word)) (some "java")
  expectEq "an interface the profile doesn't list takes the standard direction"
    (b.map (fun b => ["regex.matches", "hash.sha256", "zone.to_instant", "locale.compare", "my.thing"].map (fun i => (b.answers i).term)))
    (some ["flow-bind-java:standard-library", "flow-bind-java:standard-library", "flow-bind-java:earlier-instant",
      "flow-bind:supplied", "flow-bind:supplied"])
  -- A package's name
  for p in ["flows.fadingecho", "flows.shapes", "flows.corpuscheck", "flows.ops", "flows.order", "flows.loanapproval",
      "flows.label", "flows.zones", "flows.zoneslater", "org.example.flows.echo2"] do
    expectEq s!"the package {p} is a name Java takes" (v.refusesPackage p) none
  expectError "a package's name in capitals is refused" (read (binding "flows.FadingEcho")) ["flows.FadingEcho", "can't be a Java package", "small letters"]
  expectError "one with a word Java keeps is refused" (read (binding "flows.package")) ["flows.package", "can't be a Java package"]
  expectError "an empty one is refused" (read (binding "")) ["can't be a Java package"]
  expectError "one of a single segment is refused" (read (binding "fadingecho")) ["fadingecho", "two segments"]
  expectError "one with an empty segment is refused" (read (binding "flows..echo")) ["can't be a Java package"]
  expectError "one that starts with a digit is refused" (read (binding "flows.9lives")) ["can't be a Java package"]
  expectError "one with a segment the package keeps for its own folders is refused" (read (binding "flows.bodies.echo")) ["can't be a Java package", "bodies"]
  expectError "and so is one that ends in such a segment" (read (binding "flows.runtime")) ["can't be a Java package", "runtime"]
  expectError "Python's name for a package is refused" (read (binding "fading_echo")) ["can't be a Java package"]
  expectEq "a package named after a flow file" (["fading-echo", "9-lives", "class", "Loan_Approval.v2"].map v.packageFor)
    ["flows.fadingecho", "flows.p9lives", "flows.classflow", "flows.loanapprovalv2"]
  check "and each such name is one Java takes"
    (["fading-echo", "9-lives", "class", "", "é"].all (fun s => (v.refusesPackage (v.packageFor s)).isNone))
  -- Another language's directions
  expectError "Python's naming in a Java profile is refused"
    (read (binding "flows.x" (profile [("naming", py "pep-8" "naming")]))) ["flow-bind-py:pep-8", "flow-bind-py", "flow-bind-java"]
  expectError "Python's layout in a Java profile is refused"
    (read (binding "flows.x" (profile [("layout", py "src-layout" "layout")]))) ["flow-bind-py:src-layout", "flow-bind-java"]
  expectError "Python's tests in a Java profile are refused"
    (read (binding "flows.x" (profile [("tests", py "unittest" "tests")]))) ["flow-bind-py:unittest", "flow-bind-java"]
  expectError "Python's answer to an interface in a Java profile is refused"
    (read (binding "flows.x" (profile [("provides", Json.mkObj [("hash.sha256", py "standard-library" "provides")])])))
    ["flow-bind-py:standard-library", "flow-bind-java"]
  expectError "Python's direction for a body in a Java profile is refused"
    (read (binding "flows.x" (profile [("bodies", .arr #[py "no-network" "body" "instructed"])]))) ["flow-bind-py:no-network", "flow-bind-java"]
  expectError "Python's command in a Java profile is refused"
    (read (binding "flows.x" (profile [("command", py "argparse" "command")]))) ["flow-bind-py:argparse", "flow-bind-java"]
  -- What answers an interface
  expectError "the library's direction doesn't say which instant a local time that comes twice gives"
    (read (binding "flows.x" (profile [("provides", Json.mkObj [("zone.to_instant", java "standard-library" "provides")])])))
    ["zone.to_instant", "flow-bind-java:earlier-instant", "flow-bind-java:later-instant"]
  expectError "the library's direction can't answer what the JDK has no answer for"
    (read (binding "flows.x" (profile [("provides", Json.mkObj [("locale.upper", java "standard-library" "provides")])])))
    ["locale.upper", "Java's library has no answer", "flow-bind:supplied"]
  expectError "a direction for one interface can't answer another"
    (read (binding "flows.x" (profile [("provides", Json.mkObj [("hash.sha256", java "later-instant" "provides" (some "zone.to_instant"))])])))
    ["flow-bind-java:later-instant", "zone.to_instant", "hash.sha256"]
  expectEq "the later instant is a direction a profile may name"
    ((read (binding "flows.x" (profile [("provides", Json.mkObj [("zone.to_instant", java "later-instant" "provides" (some "zone.to_instant"))])]))).toOption.map
      (fun b => (b.answers "zone.to_instant").term)) (some "flow-bind-java:later-instant")
  -- The command and the API
  let command := interface "command" "fading-echo"
  let api := interface "api" "Fading echo"
  let both := profile [("command", java "picocli" "command"), ("api", java "spring-boot" "api")]
  expectEq "a profile may name picocli for its command and Spring Boot for its API"
    ((read (binding "flows.x" both [command, api])).toOption.map (fun b =>
      (b.profile.command.map (·.term), b.profile.api.map (·.term), b.interfaces.map (·.kind))))
    (some (some "flow-bind-java:picocli", some "flow-bind-java:spring-boot", ["command", "api"]))
  expectError "a command with a profile that has no command direction is refused"
    (read (binding "flows.x" (profile [("api", java "spring-boot" "api")]) [command])) ["the command fading-echo", "no command direction"]
  expectError "an API with a profile that has no api direction is refused"
    (read (binding "flows.x" (profile [("command", java "picocli" "command")]) [api])) ["the API Fading echo", "no api direction"]
  expectError "the command's direction can't be the API's"
    (read (binding "flows.x" (profile [("api", java "picocli" "api")]))) ["flow-bind-java:picocli", "command", "api"]
  expectError "nor the API's the command's"
    (read (binding "flows.x" (profile [("command", java "spring-boot" "command")]))) ["flow-bind-java:spring-boot", "api", "command"]
  expectError "a direction of another slot can't build a command"
    (read (binding "flows.x" (profile [("command", java "maven" "command")]))) ["flow-bind-java:maven", "layout", "command"]
  expectError "Python's API in a Java profile is refused"
    (read (binding "flows.x" (profile [("api", py "fastapi" "api")]))) ["flow-bind-py:fastapi", "flow-bind-java"]
  expectError "and a direction Java doesn't have"
    (read (binding "flows.x" (profile [("api", java "quarkus" "api")]))) ["flow-bind-java:quarkus"]

end Tests.JavaVocabulary
