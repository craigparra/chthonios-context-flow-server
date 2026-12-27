import Tests.Emit
open Tests Flow

/-! The binding `flow emit` follows: a profile's directions, the names, and what is refused. -/
namespace Tests.Binding
open Tests.Emit (has)
open Tests.Command (parse)
open Lean (Json)

def term (name slot mode : String) (interface : Option String := none) (comment : String := "Do it this way, and no other.") : Json :=
  Json.mkObj ([("term", .str name), ("slot", .str slot), ("mode", .str mode), ("label", .str name), ("comment", .str comment)]
    ++ (interface.map (fun i => [("interface", Json.str i)])).getD [])

def py (name slot : String) (interface : Option String := none) : Json := term s!"flow-bind-py:{name}" slot "determined" interface
def supplied : Json := term "flow-bind:supplied" "provides" "instructed" none "Whoever uses the package supplies the answer."
def noNetwork : Json := term "flow-bind-py:no-network" "body" "instructed" none "The body opens no network connection."
def idempotent : Json := term "flow-bind-py:idempotent" "body" "instructed" none "Running the body twice is as running it once."

def profile (fields : List (String × Json) := []) : Json :=
  let base : List (String × Json) := [("name", .str "python-library"), ("language", py "python-3-12" "language"),
    ("component", term "flow-bind:library" "component" "determined"), ("naming", py "pep-8" "naming"),
    ("layout", py "src-layout" "layout"), ("tests", py "unittest" "tests"),
    ("provides", Json.mkObj [("zone.to_instant", py "later-instant" "provides" (some "zone.to_instant"))]),
    ("bodies", .arr #[noNetwork])]
  Json.mkObj (base.filter (fun (k, _) => !fields.any (·.1 == k)) ++ fields.filter (fun (_, v) => v != .null))

def binding (fields : List (String × Json) := []) (prof : Json := profile) : Json :=
  let base : List (String × Json) := [("binding", .str "echo-python"), ("flow", .str "echo-text"), ("package", .str "fading_echo"),
    ("exports", .arr #[Json.mkObj [("name", .str "echo"), ("flows", .arr #[.str "echo-text", .str "echo-words"])]]),
    ("bodies", Json.mkObj [("fetch", .arr #[idempotent, noNetwork])]), ("profile", prof)]
  Json.mkObj (base.filter (fun (k, _) => !fields.any (·.1 == k)) ++ fields.filter (fun (_, v) => v != .null))

def read (j : Json) : Except String Emit.Binding := Emit.Binding.read "x.json" (some j)
def digest (j : Json) : String := ((read j).map (·.digest)).toOption.getD "refused"
def withProvides (kvs : List (String × Json)) : Json := binding [] (profile [("provides", Json.mkObj kvs)])

def run : IO Unit := do
  let b := (read binding).toOption
  expectEq "the exported binding reads: its names" (b.map (fun b => (b.name, b.flow, b.package))) (some ("echo-python", some "echo-text", "fading_echo"))
  expectEq "its exports" (b.map (fun b => b.exports.map (fun e => (e.name, e.flows)))) (some [("echo", ["echo-text", "echo-words"])])
  expectEq "its profile's directions" (b.map (fun b => (b.profile.name, b.profile.language.term, b.profile.naming.term, b.profile.tests.term)))
    (some ("python-library", "flow-bind-py:python-3-12", "flow-bind-py:pep-8", "flow-bind-py:unittest"))
  expectEq "what a provided interface is answered by" (b.map (fun b => (b.answers "zone.to_instant").term)) (some "flow-bind-py:later-instant")
  expectEq "an interface the profile doesn't list takes the standard direction"
    (b.map (fun b => ["regex.matches", "hash.sha256", "locale.compare", "my.thing"].map (fun i => (b.answers i).term)))
    (some ["flow-bind-py:standard-library", "flow-bind-py:standard-library", "flow-bind:supplied", "flow-bind:supplied"])
  expectEq "and zone.to_instant the earlier instant"
    ((read (withProvides [])).toOption.map (fun b => (b.answers "zone.to_instant").term)) (some "flow-bind-py:earlier-instant")
  expectEq "the directions for a body: the profile's, then the binding's"
    (b.map (fun b => ((b.bodyDirections "f" "f" "FETCH").map (·.term), (b.bodyDirections "f" "f" "other").map (·.term), (b.bodyDirections "f" "g" "fetch").map (·.term))))
    (some (["flow-bind-py:no-network", "flow-bind-py:idempotent"], ["flow-bind-py:no-network"], ["flow-bind-py:no-network"]))
  expectEq "a profile needs only a language and a component"
    ((read (binding [("exports", .null), ("bodies", .null)] (profile [("naming", .null), ("layout", .null), ("tests", .null),
      ("provides", .null), ("bodies", .null)]))).toOption.map (fun b => (b.profile.naming.term, b.profile.layout.term, b.profile.tests.term, b.exports.length)))
    (some ("flow-bind-py:pep-8", "flow-bind-py:src-layout", "flow-bind-py:unittest", 0))
  -- What is refused, each by name
  expectError "a determined direction the generator has no row for"
    (read (binding [] (profile [("layout", py "flat-layout" "layout")]))) ["flow-bind-py:flat-layout", "flow-bind-py:src-layout"]
  expectError "a direction in another slot's field"
    (read (binding [] (profile [("naming", py "unittest" "tests")]))) ["naming", "flow-bind-py:unittest", "tests"]
  expectError "a direction that says a slot its row doesn't"
    (read (binding [] (profile [("naming", py "unittest" "naming")]))) ["flow-bind-py:unittest", "tests", "naming"]
  expectError "a provides direction for another interface"
    (read (withProvides [("regex.matches", py "later-instant" "provides" (some "zone.to_instant"))])) ["regex.matches", "flow-bind-py:later-instant", "zone.to_instant"]
  expectError "the standard library on an interface it can't answer"
    (read (withProvides [("locale.compare", py "standard-library" "provides")])) ["locale.compare", "flow-bind-py:standard-library", "flow-bind:supplied"]
  expectError "the standard library on zone.to_instant, which doesn't say which instant"
    (read (withProvides [("zone.to_instant", py "standard-library" "provides")])) ["zone.to_instant", "flow-bind-py:earlier-instant"]
  expectError "another language, with Python's directions"
    (read (binding [] (profile [("language", term "flow-bind-js:node-22" "language" "determined")]))) ["flow-bind-js:node-22", "flow-bind-py:pep-8"]
  expectError "a row's direction called instructed"
    (read (binding [] (profile [("naming", term "flow-bind-py:pep-8" "naming" "instructed")]))) ["flow-bind-py:pep-8", "determined"]
  expectError "a body direction called determined"
    (read (binding [("bodies", Json.mkObj [("fetch", .arr #[term "flow-bind-py:no-network" "body" "determined"])])])) ["flow-bind-py:no-network", "fetch"]
  expectError "a body direction of another slot"
    (read (binding [] (profile [("bodies", .arr #[supplied])]))) ["flow-bind:supplied", "body", "provides"]
  expectError "an instructed direction that says nothing"
    (read (binding [] (profile [("bodies", .arr #[term "flow-bind-py:no-network" "body" "instructed" none "  "])]))) ["flow-bind-py:no-network", "comment"]
  expectError "an unknown mode"
    (read (binding [] (profile [("bodies", .arr #[term "flow-bind-py:no-network" "body" "generated"])]))) ["generated", "determined", "instructed"]
  expectError "an unknown field of the binding" (read (binding [("source", .str "print(1)")])) ["unknown field source"]
  expectError "an unknown field of the profile" (read (binding [] (profile [("template", .str "def f(): ...")]))) ["unknown field template"]
  expectError "an unknown field of a direction"
    (read (binding [] (profile [("naming", (py "pep-8" "naming").setObjVal! "code" (.str "x = 1"))]))) ["unknown field code"]
  expectError "a direction that is text" (read (binding [] (profile [("naming", .str "PEP 8")]))) ["naming", "object"]
  expectError "a profile without a language" (read (binding [] (profile [("language", .null)]))) ["language"]
  expectError "a profile without a component" (read (binding [] (profile [("component", .null)]))) ["component"]
  expectError "a binding without a package" (read (binding [("package", .null)])) ["package"]
  expectError "a package Python can't name" (read (binding [("package", .str "Fading-Echo")])) ["Fading-Echo"]
  expectError "an interface's name that is none" (read (withProvides [("Regex Matches", supplied)])) ["Regex Matches"]
  -- The three words of piece 2 are no binding now
  expectError "a file with no profile isn't a binding"
    (Emit.Binding.read "x.json" (some (parse "{\"package\":\"fading_echo\",\"language\":\"python\",\"component\":\"library\"}"))) ["profile", "exported binding"]
  expectError "nor is one that isn't an object" (Emit.Binding.read "x.json" (some (.str "fading_echo"))) ["profile"]
  let bare := (Emit.Binding.read "some/dir/Fading-Echo.json" none).toOption
  expectEq "with no binding at all it is Python's standard profile, and the package is named after the flow file"
    (bare.map (fun b => (b.package, b.profile.language.term, b.profile.component.term, (b.answers "zone.to_instant").term)))
    (some ("fading_echo", "flow-bind-py:python-3-12", "flow-bind:library", "flow-bind-py:earlier-instant"))
  expectEq "the three words, as the emit record holds them" (b.map (·.words.compress))
    (some "{\"component\":\"library\",\"language\":\"python\",\"package\":\"fading_echo\"}")
  -- The digest
  check "the binding's digest is a SHA-256" ((digest binding).length == 64 && digest binding != "refused")
  expectEq "it is the same whatever the order of the keys" (digest (parse (binding.pretty))) (digest binding)
  check "it differs when a determined direction does"
    (digest binding != digest (withProvides [("zone.to_instant", py "earlier-instant" "provides" (some "zone.to_instant"))]))
  expectEq "a direction that is the standard one is the same listed or not"
    (digest (withProvides [("zone.to_instant", py "earlier-instant" "provides" (some "zone.to_instant")), ("regex.matches", py "standard-library" "provides")]))
    (digest (withProvides []))
  check "it differs when an instructed direction's text does"
    (digest binding != digest (binding [("bodies", Json.mkObj [("fetch", .arr #[term "flow-bind-py:no-network" "body" "instructed" none "Another text entirely."])])]))
  expectEq "and not when a determined direction's text does, which changes no byte of the package"
    (digest (binding [] (profile [("naming", term "flow-bind-py:pep-8" "naming" "determined" none "Reworded.")]))) (digest binding)
  check "it differs when the package's name does" (digest binding != digest (binding [("package", .str "other")]))
  check "and when an exported name does"
    (digest binding != digest (binding [("exports", .arr #[Json.mkObj [("name", .str "speak"), ("flows", .arr #[.str "echo-text"])]])]))
  expectEq "each interface Python's library answers has a default, and no other has"
    ((Emit.Py.vocabulary.libraryAnswers ++ ["locale.compare", "my.thing"]).filter (fun i => (Emit.Py.standardDefault i).isNone)) ["locale.compare", "my.thing"]
  -- A binding is of one flow
  let echo ← Tests.Review.flowsOf "examples/fading-echo.json"
  let file ← Tests.Emit.readFile "examples/fading-echo.json"
  expectError "a binding of another flow isn't followed"
    (Emit.package file echo "echo-words" ((read (binding [("exports", .null), ("bodies", .null)])).toOption.getD { package := "p" }) "sound")
    ["echo-python", "echo-text", "echo-words"]
  check "and of the flow that is asked for, it is, whatever the case"
    ((Emit.package file echo "Echo-Text" ((read (binding [("exports", .null), ("bodies", .null)])).toOption.getD { package := "p" }) "sound").isOk)
  -- What every language's package is held to, whoever writes it
  let bound := (read (binding [("exports", .null), ("bodies", .null)])).toOption.getD { package := "p" }
  let fake : List Emit.File → Emit.Emitter := fun files =>
    { language := "x", once := fun _ => false, package := fun _ _ _ _ _ => pure files }
  let listing : List (String × Bool) → Emit.File := fun entries =>
    ⟨"flow-manifest.json", (Json.mkObj [("files", .arr (entries.map (fun (p, o) =>
      Json.mkObj ([("path", .str p)] ++ (if o then [("once", .bool true)] else [])))).toArray),
      ("tests", Emit.testsJson echo (echo.headD { name := "x", start := "x", nodes := [], edges := [] }) bound)]).pretty, false⟩
  let a : Emit.File := ⟨"a.txt", "a", false⟩
  let body : Emit.File := ⟨"b/body.txt", "b", true⟩
  let held := fun (files : List Emit.File) => Emit.packageWith (fake files) file echo "echo-text" bound "sound"
  check "a package whose manifest lists its files, in order of path, is taken"
    ((held [a, body, listing [("a.txt", false), ("b/body.txt", true)]]).isOk)
  expectError "a binding of another flow is refused before its language is asked"
    (Emit.packageWith (fake []) file echo "echo-words" bound "sound") ["echo-python", "echo-text", "echo-words"]
  expectError "a package whose manifest doesn't say how it is tested is refused"
    (held [a, ⟨"flow-manifest.json", (Json.mkObj [("files", .arr #[Json.mkObj [("path", .str "a.txt")]])]).pretty, false⟩]) ["flow-manifest.json", "tested"]
  expectError "a package with no manifest is refused" (held [a, body]) ["flow-manifest.json"]
  expectError "and one whose manifest leaves a file out" (held [a, body, listing [("a.txt", false)]]) ["flow-manifest.json", "b/body.txt"]
  expectError "and one whose manifest lists a file it doesn't have"
    (held [a, listing [("a.txt", false), ("b/body.txt", true)]]) ["flow-manifest.json", "b/body.txt"]
  expectError "and one whose manifest doesn't say a body is made once"
    (held [a, body, listing [("a.txt", false), ("b/body.txt", false)]]) ["b/body.txt", "once"]
  expectError "a path outside the folder is refused"
    (held [⟨"../a.txt", "a", false⟩, listing [("../a.txt", false)]]) ["../a.txt"]
  expectError "two files at one path are refused" (held [a, a, listing [("a.txt", false)]]) ["a.txt"]
  expectError "files out of order of path are refused" (held [body, a, listing [("a.txt", false), ("b/body.txt", true)]]) ["order"]
  -- The rows, which tools/test_directions.py holds to the pack's vocabulary
  let rows ← IO.FS.readFile "examples/bindings/rows.json"
  expectEq "examples/bindings/rows.json is what the generator follows" rows (Emit.rowsJson.pretty ++ "\n")
  expectEq "a row for each determined direction: the core's, then Python's" ((Emit.rows.map (·.term)).take 11)
    ["flow-bind:library", "flow-bind-py:argparse", "flow-bind-py:ast-mutation", "flow-bind-py:earlier-instant", "flow-bind-py:fastapi", "flow-bind-py:later-instant", "flow-bind-py:pep-8", "flow-bind-py:python-3-12",
     "flow-bind-py:src-layout", "flow-bind-py:standard-library", "flow-bind-py:unittest"]
  expectEq "then each other language's, in the order of the vocabularies" ((Emit.rows.map (·.term)).drop 11)
    ((Emit.vocabularies.drop 1).flatMap (fun v => v.rows.map (·.term)))
  -- A language is a row
  let other := fun (language : String) (more : List (String × Json)) =>
    binding [] (profile ([("language", term language "language" "determined"), ("naming", .null), ("layout", .null),
      ("tests", .null), ("provides", .null), ("bodies", .null)] ++ more))
  for language in (Emit.vocabularies.filter (·.standard.isNone)).map (·.language) do
    expectError s!"a language with no emitter yet is refused by name: {language}" (read (other language []))
      [s!"the binding: flow emit has no emitter for {language} yet"]
  expectError "a profile takes its directions from its language's vocabulary and the core's"
    (read (other "flow-bind-js:node-22" [("naming", py "pep-8" "naming")])) ["flow-bind-js:node-22", "flow-bind-py:pep-8", "flow-bind-js", "flow-bind-py"]
  expectError "and so does what answers an interface"
    (read (other "flow-bind-js:node-22" [("provides", Json.mkObj [("regex.matches", py "standard-library" "provides")])]))
    ["flow-bind-js:node-22", "flow-bind-py:standard-library"]
  expectError "a language no vocabulary has is no direction"
    (read (other "flow-bind-xx:nothing" [])) ["flow emit has no direction flow-bind-xx:nothing", "flow-bind-py:python-3-12", "flow-bind-js:node-22"]
  expectError "a direction that isn't a language's can't stand as one"
    (read (other "flow-bind-py:pep-8" [])) ["flow-bind-py:pep-8", "naming", "language"]
  expectEq "a package's name is held to its language's rule: Python's own modules, for Python"
    ((Emit.Py.vocabulary.refusesPackage "json").isSome, (Emit.Py.vocabulary.refusesPackage "Fading-Echo").isSome,
      (Emit.Py.vocabulary.refusesPackage "fading_echo").isSome) (true, true, false)
  expectEq "each vocabulary's word for its language, as an emit's record has it" (Emit.vocabularies.map (·.word)) ["python", "javascript", "java", "rust"]
  expectEq "a binding's vocabulary is its language's" (b.map (fun b => b.vocabulary.group)) (some "flow-bind-py")
  expectEq "what each library answers, by vocabulary, for rows.json"
    ((Emit.rowsJson.getObjVal? "answered").toOption.map (fun a => Emit.vocabularies.map (fun v =>
      ((a.getObjValAs? (Array String) v.group).toOption.map (·.size)))))
    (some (Emit.vocabularies.map (fun v => some v.libraryAnswers.length)))
  for eg in ["corpus-check", "fading-echo", "label", "loan-approval", "ops", "order", "shapes", "zones", "zones-later"] do
    let j ← Tests.Emit.readFile s!"examples/bindings/{eg}.json"
    expectEq s!"the binding of {eg} is Python's" ((read j).toOption.map (fun b => (b.words.getObjValAs? String "language").toOption)) (some (some "python"))

def opsWith (provides : List (String × Json)) : IO (List Emit.File) := do
  let flows ← Tests.Review.flowsOf "examples/emitted/ops.json"
  let file ← Tests.Emit.readFile "examples/emitted/ops.json"
  let b := (read (binding [("binding", .str "ops-python"), ("flow", .str "ops"), ("package", .str "ops"), ("exports", .null), ("bodies", .null)]
    (profile [("provides", Json.mkObj provides), ("bodies", .null)]))).toOption.getD { package := "refused" }
  match Emit.package file flows "ops" b "sound" with
  | .ok files => pure files
  | .error e =>
    check s!"ops is emitted ({e})" false
    pure []

def text (files : List Emit.File) (path : String) : String := ((files.find? (·.path == path)).map (·.content)).getD ""

/-- What a direction for a provided interface does to the package. -/
def runProvided : IO Unit := do
  let standard ← opsWith []
  let later ← opsWith [("zone.to_instant", py "later-instant" "provides" (some "zone.to_instant"))]
  let none' ← opsWith [("hash.sha256", supplied), ("zone.to_instant", supplied)]
  let provided := fun (fs : List Emit.File) => text fs "src/ops/provided.py"
  let entry := fun (fs : List Emit.File) (interface : String) =>
    let manifest := (Json.parse (text fs "flow-manifest.json")).toOption.getD .null
    (((manifest.getObjValAs? (Array Json) "provided").toOption.getD #[]).toList.find? (fun e =>
      (e.getObjValAs? String "interface").toOption == some interface)).map (·.compress)
  -- The instant of a local time that comes twice
  check "the standard direction gives the earlier instant"
    (has (provided standard) "this gives the earlier." && has (provided standard) "wall.replace(tzinfo=zone_).utcoffset()" && !has (provided standard) "fold=1")
  check "later-instant gives the later"
    (has (provided later) "this gives the later." && has (provided later) "wall.replace(tzinfo=zone_, fold=1).utcoffset()")
  expectEq "the manifest says which direction answered"
    ((entry standard "zone.to_instant"), (entry later "zone.to_instant"))
    (some "{\"default\":\"zoneinfo\",\"direction\":\"flow-bind-py:earlier-instant\",\"held\":\"tests/test_provided.py: its type, and which instant a local time that comes twice gives\",\"interface\":\"zone.to_instant\"}",
     some "{\"default\":\"zoneinfo\",\"direction\":\"flow-bind-py:later-instant\",\"held\":\"tests/test_provided.py: its type, and which instant a local time that comes twice gives\",\"interface\":\"zone.to_instant\"}")
  check "only that method differs between the two packages' sources"
    ((standard.zip later).all (fun (x, y) => x.path == y.path && (x.content == y.content
      || ["src/ops/provided.py", "tests/test_provided.py", "flow-manifest.json", "flow-directions.json"].contains x.path)))
  -- Lean makes the arguments, and says what it knows of each
  let fx := (Json.parse (text later "tests/fixtures/provided/zone.to_instant.json")).toOption.getD .null
  let cases := ((fx.getObjValAs? (Array Json) "cases").toOption.getD #[]).toList
  let named := fun (n : String) => ((cases.find? (fun c => (c.getObjValAs? String "name").toOption == some n)).map (·.compress)).getD ""
  expectEq "a local time that comes twice is a fixture" (named "comes-twice")
    "{\"comes\":\"twice\",\"in\":{\"date\":\"2021-11-07\",\"time\":\"01:30:00\",\"zone\":\"America/New_York\"},\"name\":\"comes-twice\"}"
  expectEq "and one that never comes" (named "comes-never")
    "{\"comes\":\"never\",\"in\":{\"date\":\"2021-03-14\",\"time\":\"02:30:00\",\"zone\":\"America/New_York\"},\"name\":\"comes-never\"}"
  expectEq "and one in UTC, whose instant Lean computes" (named "in-utc")
    "{\"comes\":\"once\",\"in\":{\"date\":\"2021-06-01\",\"time\":\"12:00:00\",\"zone\":\"UTC\"},\"name\":\"in-utc\",\"out\":\"2021-06-01T12:00:00Z\"}"
  let tests := fun (fs : List Emit.File) => text fs "tests/test_provided.py"
  check "the test holds the default to its direction: the other instant is before the later"
    (has (tests later) "            self.assertEqual([step < 0 for step in other], [True], repr(result))\n")
  check "and after the earlier"
    (has (tests standard) "            self.assertEqual([step < 0 for step in other], [False], repr(result))\n")
  check "a time that never comes has no instant, and one in UTC has the instant Lean computes"
    (has (tests later) "            if comes == \"never\":\n                self.assertIsNone(result)\n"
      && has (tests later) "        if \"out\" in case:\n            self.same(written, case[\"out\"])\n")
  -- An interface the package doesn't answer
  check "supplied leaves no default: the method has no answer"
    (has (provided none') "        raise NoAnswer(\"hash.sha256\", data)\n" && !has (provided none') "hashlib"
      && has (provided none') "        raise NoAnswer(\"zone.to_instant\", date, time, zone)\n")
  check "and the other defaults stay" (has (provided none') "import zlib" && has (provided standard) "return hashlib.sha256(data).digest()")
  expectEq "the manifest says so" (entry none' "hash.sha256")
    (some "{\"default\":null,\"direction\":\"flow-bind:supplied\",\"held\":null,\"interface\":\"hash.sha256\"}")
  check "the test holds Standard to having no answer for it"
    (has (tests none') "    \"\"\"hash.sha256 has no default: Standard has no answer for it.\"\"\"\n" && !has (tests none') "is the digest Lean computes")
  expectEq "the generator's version, now that a package's bytes differ" Emit.version "0.3.0"

def exportsOf (kvs : List (String × List String)) : Json :=
  .arr (kvs.map (fun (n, fs) => Json.mkObj [("name", .str n), ("flows", .arr (fs.map Json.str).toArray)])).toArray

def emitWith (path flow package : String) (exports : List (String × List String)) : IO (Except String (List Emit.File)) := do
  let flows ← Tests.Review.flowsOf path
  let file ← Tests.Emit.readFile path
  pure (do
    let b ← read (binding [("binding", .str "b"), ("flow", .str flow), ("package", .str package), ("exports", exportsOf exports),
      ("bodies", .null)] (profile [("provides", .null), ("bodies", .null)]))
    Emit.package file flows flow b "sound")

/-- The names a package exports. -/
def runExports : IO Unit := do
  let echoOf := fun (exports : List (String × List String)) => emitWith "examples/fading-echo.json" "echo-text" "fading_echo" exports
  let echo := (← echoOf [("echo", ["echo-text", "echo-words"])]).toOption.getD []
  expectEq "one name for two flows is one function, which runs the flow its input is of" (text echo "src/fading_echo/_exports.py")
    ((text echo "src/fading_echo/codec.py").splitOn "\n" |>.headD "" |> (· ++ "\n" ++
     "\"\"\"The names fading_echo exports, as its binding gives them.\"\"\"\n\n" ++
     "from __future__ import annotations\n\n" ++
     "from . import echo_text, echo_words\n" ++
     "from ._runtime import Rest\n" ++
     "from .types import FadeInput, SplitTextInput\n\n\n" ++
     "def echo(input: SplitTextInput | FadeInput) -> Rest:\n" ++
     "    \"\"\"Runs echo-text when given SplitTextInput and echo-words when given FadeInput, until the run rests.\"\"\"\n" ++
     "    if isinstance(input, SplitTextInput):\n" ++
     "        return echo_text.run(input)\n" ++
     "    if isinstance(input, FadeInput):\n" ++
     "        return echo_words.run(input)\n" ++
     "    raise TypeError(f\"echo takes SplitTextInput or FadeInput, not {type(input).__name__}\")\n"))
  let init := text echo "src/fading_echo/__init__.py"
  check "the package exports it" (has init "from ._exports import echo\n" && has init "\"Waiting\", \"codec\", \"echo\", \"echo_text\", \"echo_words\"]")
  let tests := text echo "tests/test_exports.py"
  check "and holds it to each flow's own run fixtures, which Lean's evaluator made"
    (has tests "import test_echo_text  # noqa: E402\nimport test_echo_words  # noqa: E402\n"
      && has tests ("class EchoOfEchoTextTest(test_echo_text.RunTest):\n" ++
        "    \"\"\"echo, given an input of echo-text, rests as Lean's evaluator says echo-text does.\"\"\"\n\n" ++
        "    entry = staticmethod(fading_echo.echo)\n")
      && has tests "class EchoOfEchoWordsTest(test_echo_words.RunTest):\n")
  let runTest := text echo "tests/test_echo_text.py"
  check "a flow's own run test goes through an entry that the export's test replaces"
    (has runTest "    entry = staticmethod(echo_text.run)\n" && has runTest "        rest = self.entry(codec.INPUT_FROM_JSON[")
  let plain := (← echoOf []).toOption.getD []
  check "a binding that exports nothing has no such files"
    (!plain.isEmpty && !plain.any (fun f => f.path == "src/fading_echo/_exports.py" || f.path == "tests/test_exports.py")
      && !has (text plain "src/fading_echo/__init__.py") "_exports")
  let order := (← emitWith "examples/order.json" "order-total" "order" [("total", ["order-total"])]).toOption.getD []
  check "one name for one flow is that flow's run"
    (has (text order "src/order/_exports.py") "\nfrom .order_total import run as total\n" && !has (text order "src/order/_exports.py") "def ")
  -- What is refused, each by name
  expectError "a name twice" (← echoOf [("echo", ["echo-text"]), ("Echo", ["echo-words"])]) ["Echo", "twice"]
  expectError "a name the package has already: a module" (← echoOf [("echo_text", ["echo-text"])]) ["echo_text", "already"]
  expectError "a type" (← echoOf [("FadeInput", ["echo-words"])]) ["FadeInput", "already"]
  expectError "what a run may rest as" (← echoOf [("Ended", ["echo-words"])]) ["Ended", "already"]
  expectError "run, which every flow's module has" (← echoOf [("run", ["echo-text"])]) ["run"]
  expectError "a name Python keeps" (← echoOf [("class", ["echo-text"])]) ["class", "Python"]
  expectError "a name that is no name" (← echoOf [("echo text", ["echo-text"])]) ["echo text", "name"]
  expectError "a name that starts with _" (← echoOf [("_echo", ["echo-text"])]) ["_echo"]
  expectError "a flow the package doesn't hold" (← echoOf [("echo", ["echo-text", "nope"])]) ["echo", "nope"]
  expectError "a flow twice under one name" (← echoOf [("echo", ["echo-text", "Echo-Text"])]) ["echo", "echo-text", "twice"]
  let two := fun (inner bind : String) =>
    "{\"flows\":[{\"name\":\"f\",\"start\":\"a\",\"nodes\":[" ++
    "{\"name\":\"a\",\"kind\":\"function\",\"in\":\"{ n: Int }\",\"out\":\"| Go { n: Int }\",\"transform\":\"Go({ n: in.n })\"}," ++
    "{\"name\":\"b\",\"kind\":\"flow\",\"flow\":\"g\",\"in\":\"" ++ inner ++ "\",\"out\":\"| Done\",\"ends\":[\"Done\"]}]," ++
    "\"edges\":[{\"name\":\"go\",\"from\":\"a\",\"case\":\"Go\",\"to\":\"b\",\"bind\":\"" ++ bind ++ "\"}]}," ++
    "{\"name\":\"g\",\"start\":\"a\",\"nodes\":[{\"name\":\"a\",\"kind\":\"function\",\"in\":\"" ++ inner ++ "\",\"out\":\"| Done\",\"ends\":[\"Done\"],\"transform\":\"Done\"}],\"edges\":[]}]}"
  let both := fun (src : String) => do
    let flows ← Tests.Emit.loaded src
    let b ← read (binding [("binding", .str "b"), ("flow", .str "f"), ("package", .str "p"), ("exports", exportsOf [("go", ["f", "g"])]),
      ("bodies", .null)] (profile [("provides", .null), ("bodies", .null)]))
    Emit.package (parse src) flows "f" b "sound"
  expectError "two flows with one input, which no value tells apart" (both (two "{ n: Int }" "out")) ["go", "f", "g", "AInput"]
  expectError "a flow whose input is no record, which no value says the flow of" (both (two "Int" "out.n")) ["go", "g", "record"]
  check "two flows with inputs of their own may share a name" ((both (two "{ m: Int }" "{ m: out.n }")).isOk)
  -- A flow with an effect node takes what the caller supplies, and the name passes it on.
  let effect := (two "{ m: Int }" "{ m: out.n }").replace
    "\"kind\":\"function\",\"in\":\"{ m: Int }\",\"out\":\"| Done\",\"ends\":[\"Done\"],\"transform\":\"Done\""
    "\"kind\":\"effect\",\"in\":\"{ m: Int }\",\"out\":\"| Done\",\"ends\":[\"Done\"]"
  let passed := text ((both effect).toOption.getD []) "src/p/_exports.py"
  check "what a flow's run takes beside its input is passed on"
    (has effect "\"kind\":\"effect\"" && has passed "from typing import Any\n"
      && has passed "def go(input: AInput | BInput, *given: Any, **named: Any) -> Rest:\n"
      && has passed "        return f.run(input, *given, **named)\n" && has passed "    Whatever else it is given goes to that flow's `run`.\"\"\"\n")

def awkward : String := "Say \"hi\", then a \\ and \"\"\" and\na new line, é ☃ 😀,\tand a tab."

def corpusWith (profileBodies : List Json) (bodies : List (String × List Json)) (name : String := "corpus-python") :
    IO (Except String (Emit.Binding × List Emit.File)) := do
  let flows ← Tests.Review.flowsOf "examples/corpus-check.json"
  let file ← Tests.Emit.readFile "examples/corpus-check.json"
  pure (do
    let b ← read (binding [("binding", .str name), ("flow", .str "corpus-check"), ("package", .str "corpus_check"), ("exports", .null),
      ("bodies", Json.mkObj (bodies.map (fun (k, ts) => (k, Json.arr ts.toArray))))]
      (profile [("provides", .null), ("bodies", .arr profileBodies.toArray)]))
    pure (b, ← Emit.package file flows "corpus-check" b "open"))

/-- What an instructed direction becomes: prose for whoever writes what the generator can't, and no code. -/
def runDirections : IO Unit := do
  let onlyStandard := term "flow-bind-py:standard-library-only" "body" "instructed" none "Write the body with the standard library alone."
  let odd := term "flow-bind-example:awkward" "body" "instructed" none awkward
  let (b, files) := (← corpusWith [onlyStandard] [("summarise-check", [noNetwork]), ("check-item/check-claim", [odd])]).toOption.getD ({ package := "refused" }, [])
  let told := (Json.parse (text files "flow-directions.json")).toOption.getD .null
  let bodies := ((told.getObjValAs? (Array Json) "bodies").toOption.getD #[]).toList
  let entry := fun (flow node : String) => bodies.find? (fun e =>
    (e.getObjValAs? String "flow").toOption == some flow && (e.getObjValAs? String "node").toOption == some node)
  let termsOf := fun (e : Option Json) => (((e.bind (fun e => (e.getObjValAs? (Array Json) "directions").toOption)).getD #[]).toList.filterMap (fun d =>
    (d.getObjValAs? String "term").toOption))
  expectEq "flow-directions.json lists every node the generator can't write"
    (bodies.filterMap (fun e => do pure s!"{← (e.getObjValAs? String "flow").toOption}/{← (e.getObjValAs? String "node").toOption}"))
    ["check-item/check-claim", "check-item/check-unit", "corpus-check/check-corpus", "corpus-check/summarise-check"]
  expectEq "a body's directions: the profile's, then the binding's for that node"
    (termsOf (entry "corpus-check" "summarise-check"), termsOf (entry "check-item" "check-claim"), termsOf (entry "check-item" "check-unit"))
    (["flow-bind-py:standard-library-only", "flow-bind-py:no-network"], ["flow-bind-py:standard-library-only", "flow-bind-example:awkward"],
     ["flow-bind-py:standard-library-only"])
  expectEq "each with its file and what the node is"
    ((entry "corpus-check" "summarise-check").map (fun e => ((e.getObjValAs? String "file").toOption, (e.getObjValAs? String "kind").toOption)))
    (some (some "src/corpus_check/bodies/corpus_check/summarise_check.py", some "effect"))
  expectEq "a direction's text reads back as it was written, whatever is in it"
    (((entry "check-item" "check-claim").bind (fun e => (e.getObjValAs? (Array Json) "directions").toOption)).map (fun ds =>
      ds.toList.filterMap (fun d => (d.getObjValAs? String "comment").toOption)))
    (some ["Write the body with the standard library alone.", awkward])
  expectEq "it names the binding, its profile and its digest"
    ((told.getObjValAs? String "binding").toOption, (told.getObjValAs? String "profile").toOption, (told.getObjValAs? String "digest").toOption)
    (some "corpus-python", some "python-library", some b.digest)
  let stub := text files "src/corpus_check/bodies/check_item/check_claim.py"
  check "the stub says them too, as text Python reads back: each quote and backslash escaped, on one line"
    (has stub ("    Directions, from the binding corpus-python:\n" ++
      "    - flow-bind-py:standard-library-only: Write the body with the standard library alone.\n" ++
      "    - flow-bind-example:awkward: Say \\\"hi\\\", then a \\\\ and \\\"\\\"\\\" and a new line, é ☃ 😀, and a tab.\n    \"\"\"\n"))
  let manifest := (Json.parse (text files "flow-manifest.json")).toOption.getD .null
  expectEq "the manifest holds the binding's digest" (manifest.getObjValAs? String "bindingDigest").toOption (some b.digest)
  expectEq "and what the binding says" ((manifest.getObjVal? "bound").toOption.map (·.compress)) (some b.toJson.compress)
  expectEq "and the directions each body file is made under"
    ((((manifest.getObjValAs? (Array Json) "bodies").toOption.getD #[]).toList.find? (fun e =>
      (e.getObjValAs? String "path").toOption == some "src/corpus_check/bodies/corpus_check/summarise_check.py")).map (fun e => (match e with
        | .obj kvs => Json.mkObj (kvs.toList.filter (fun (k, _) => k != "stub" && k != "brief"))
        | other => other).compress))
    (some "{\"directions\":[\"flow-bind-py:standard-library-only\",\"flow-bind-py:no-network\"],\"flow\":\"corpus-check\",\"node\":\"summarise-check\",\"path\":\"src/corpus_check/bodies/corpus_check/summarise_check.py\"}")
  check "flow-directions.json is a file of the package, and isn't made once"
    (files.any (fun f => f.path == "flow-directions.json" && !f.once))
  -- Two bindings that differ only in what an author is told
  let (_, other) := (← corpusWith [onlyStandard] [("summarise-check", [idempotent]), ("check-item/check-claim", [odd])]).toOption.getD ({ package := "refused" }, [])
  expectEq "an instructed direction decides no byte of the code: only what an author reads differs"
    ((files.zip other).filterMap (fun (x, y) => if x.content == y.content then none else some x.path))
    ["flow-directions.json", "flow-manifest.json", "src/corpus_check/bodies/corpus_check/summarise_check.py"]
  let (_, none') := (← corpusWith [] []).toOption.getD ({ package := "refused" }, [])
  check "with no directions a stub says none, and the file still lists the nodes"
    (!has (text none' "src/corpus_check/bodies/check_item/check_claim.py") "Directions" && has (text none' "flow-directions.json") "\"check-claim\"")
  expectError "a direction for a node the flows don't have"
    ((← corpusWith [] [("no-such-node", [noNetwork])]).map (·.2)) ["no-such-node", "summarise-check"]
  expectError "a direction for a node the generator writes itself"
    ((← corpusWith [] [("check-item/route-item", [noNetwork])]).map (·.2)) ["route-item", "function"]
  -- An interface the package doesn't answer
  let ops ← opsWith [("hash.sha256", term "flow-bind:supplied" "provides" "instructed" none awkward)]
  let opsTold := (Json.parse (text ops "flow-directions.json")).toOption.getD .null
  expectEq "an interface with no default is listed with the direction that leaves it so"
    ((((opsTold.getObjValAs? (Array Json) "provided").toOption.getD #[]).toList.find? (fun e =>
      (e.getObjValAs? String "interface").toOption == some "hash.sha256")).map (·.compress))
    (some (Json.mkObj [("interface", .str "hash.sha256"), ("directions", .arr #[Json.mkObj [("term", .str "flow-bind:supplied"),
      ("label", .str "flow-bind:supplied"), ("comment", .str awkward)]])]).compress)
  check "and Standard's method says it"
    (has (text ops "src/ops/provided.py") ("        \"\"\"hash.sha256 has no default: there is no answer until the caller supplies one.\n\n" ++
      "        flow-bind:supplied: Say \\\"hi\\\", then a \\\\ and"))
  -- A body someone wrote stays when the directions change
  let dir : System.FilePath := "/tmp/flow-directions-test"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  let _ ← Emit.writeOut dir files
  IO.FS.writeFile (dir / "src/corpus_check/bodies/corpus_check/summarise_check.py") "mine\n"
  let (_, _, _, kept) ← Emit.writeOut dir other
  expectEq "a body written under other directions is kept" (kept, ← IO.FS.readFile (dir / "src/corpus_check/bodies/corpus_check/summarise_check.py")) (4, "mine\n")
  check "and flow-directions.json says what applies now"
    (has (← IO.FS.readFile (dir / "flow-directions.json")) "flow-bind-py:idempotent" && !has (← IO.FS.readFile (dir / "flow-directions.json")) "flow-bind-py:no-network")

/-- Each checked-in package is what `flow emit` gives for its flow and its binding in `examples/bindings`. -/
def runGolden : IO Unit := do
  for (name, path, flow, verdict) in [
      ("fading-echo", "examples/fading-echo.json", "echo-text", "sound"), ("shapes", "examples/emitted/shapes.json", "json", "open"),
      ("corpus-check", "examples/corpus-check.json", "corpus-check", "sound"), ("ops", "examples/emitted/ops.json", "ops", "sound"),
      ("order", "examples/order.json", "order-total", "sound"), ("label", "examples/label.json", "label-file", "sound"),
      ("zones", "examples/zones.json", "zones", "sound"), ("zones-later", "examples/zones.json", "zones", "sound")] do
    let flows ← Tests.Review.flowsOf path
    let file ← Tests.Emit.readFile path
    let bound ← Tests.Emit.readFile s!"examples/bindings/{name}.json"
    match (Emit.Binding.read path (some bound)).bind (fun b => Emit.package file flows flow b verdict) with
    | .ok files => Tests.Emit.golden name files
    | .error e => check s!"{name} is emitted with its binding ({e})" false
  let echo := (Emit.Binding.read "x" (some (← Tests.Emit.readFile "examples/bindings/fading-echo.json"))).toOption
  expectEq "the echo's binding exports one name for its two flows" (echo.map (fun b => b.exports.map (fun e => (e.name, e.flows))))
    (some [("echo", ["echo-text", "echo-words"])])
  let later := (Emit.Binding.read "x" (some (← Tests.Emit.readFile "examples/bindings/zones-later.json"))).toOption
  let earlier := (Emit.Binding.read "x" (some (← Tests.Emit.readFile "examples/bindings/zones.json"))).toOption
  check "the two bindings of zones differ in one direction, and so in their digests"
    ((later.map (fun b => (b.answers "zone.to_instant").term)) == some "flow-bind-py:later-instant"
      && (earlier.map (fun b => (b.answers "zone.to_instant").term)) == some "flow-bind-py:earlier-instant"
      && later.map (·.digest) != earlier.map (·.digest))

/-- A binding's interfaces: what is read, what is refused, and what the digest follows. -/
def runInterfaces : IO Unit := do
  let argparse := py "argparse" "command"
  let withCommand := profile [("command", argparse)]
  let op := fun (fields : List (String × Json)) => Json.mkObj ([("flow", Json.str "echo-text")] ++ fields)
  let echoOp := op [("content", .str "text"), ("plain", Json.mkObj [("Spoken", .str "text")]), ("quiet", .arr #[.str "Echo-Words/Silent"])]
  let command := fun (name : String) (ops : List Json) => Json.mkObj [("kind", .str "command"), ("name", .str name), ("operations", .arr ops.toArray)]
  let bound := fun (interfaces : List Json) (prof : Json) => binding [("interfaces", .arr interfaces.toArray)] prof
  let b := (read (bound [command "fading-echo" [echoOp]] withCommand)).toOption
  expectEq "a command is read: its kind, its name and its flow"
    (b.map (fun b => b.interfaces.map (fun i => (i.kind, i.name, i.operations.map (·.flow))))) (some [("command", "fading-echo", ["echo-text"])])
  expectEq "and its operation: the content, the plain fields, the failing endings, the quiet handoffs"
    (b.map (fun b => b.interfaces.flatMap (fun i => i.operations.map (fun o => (o.content, o.plain, o.fails, o.quiet)))))
    (some [(some "text", [("Spoken", "text")], [], ["Echo-Words/Silent"])])
  expectEq "the profile's command direction" (b.map (fun b => b.profile.command.map (·.term))) (some (some "flow-bind-py:argparse"))
  expectEq "a profile has no command unless it says so" ((read binding).toOption.map (fun b => (b.profile.command.isNone, b.interfaces.length))) (some (true, 0))
  -- The digest
  check "no interfaces and an empty list of them are one binding" (digest binding == digest (bound [] profile) && (digest binding).length == 64)
  check "a profile's command changes the digest" (digest binding != digest (binding [] withCommand))
  check "so does a command" (digest (binding [] withCommand) != digest (bound [command "fading-echo" [echoOp]] withCommand))
  let failing := fun (cases : List String) => bound [command "c" [op [("fails", .arr (cases.map Json.str).toArray)]]] withCommand
  check "the order of the failing endings doesn't change it" (digest (failing ["A", "B"]) == digest (failing ["B", "A"]) && digest (failing ["A", "B"]) != "refused")
  check "another content field does" (digest (bound [command "c" [op [("content", .str "text")]]] withCommand)
    != digest (bound [command "c" [op [("content", .str "words")]]] withCommand))
  check "a quiet handoff's name ignores case" (digest (bound [command "c" [op [("quiet", .arr #[.str "Silent"])]]] withCommand)
    == digest (bound [command "c" [op [("quiet", .arr #[.str "silent"])]]] withCommand))
  -- What is refused, each by name
  expectError "a kind that is no interface" (read (bound [Json.mkObj [("kind", .str "screen"), ("name", .str "x"), ("operations", .arr #[op []])]] withCommand))
    ["screen", "command", "api"]
  expectError "a command of two flows" (read (bound [command "both" [op [], op []]] withCommand)) ["both", "one"]
  expectError "a command of none" (read (bound [command "none" []] withCommand)) ["none", "one"]
  expectError "a command's name that is no script's" (read (bound [command "Fading Echo" [op []]] withCommand)) ["Fading Echo", "small letters"]
  expectError "a name that would break out of where it is written" (read (bound [command "a\"\nimport os" [op []]] withCommand)) ["small letters"]
  expectError "two commands of one name" (read (bound [command "echo" [op []], command "echo" [op []]] withCommand)) ["echo", "twice"]
  expectError "a command with a profile that has no command direction" (read (bound [command "fading-echo" [echoOp]] profile))
    ["fading-echo", "command", "python-library"]
  -- An API
  let api := fun (name : String) (ops : List Json) => Json.mkObj [("kind", .str "api"), ("name", .str name), ("operations", .arr ops.toArray)]
  let other := Json.mkObj [("flow", Json.str "echo-words")]
  let withApi := profile [("api", py "fastapi" "api")]
  let both := profile [("command", argparse), ("api", py "fastapi" "api")]
  let a := (read (bound [command "fading-echo" [echoOp], api "Fading \"echo\"" [echoOp, other]] both)).toOption
  expectEq "an API is read beside a command: its title and its flows"
    (a.map (fun b => (b.interfaces.filter (·.kind == "api")).map (fun i => (i.name, i.operations.map (·.flow))))) (some [("Fading \"echo\"", ["echo-text", "echo-words"])])
  expectEq "the profile's api direction" (a.map (fun b => b.profile.api.map (·.term))) (some (some "flow-bind-py:fastapi"))
  check "a profile's api changes the digest" (digest binding != digest (binding [] withApi) && digest (binding [] withApi) != digest (binding [] withCommand))
  check "so does an API" (digest (binding [] withApi) != digest (bound [api "Echo" [echoOp]] withApi))
  expectError "an API with a profile that has no api direction" (read (bound [api "Fading echo" [op []]] withCommand)) ["Fading echo", "api", "python-library"]
  expectError "an API of no flow" (read (bound [api "Echo" []] withApi)) ["Echo", "operation"]
  expectError "an API with one flow twice, whatever its case" (read (bound [api "Echo" [op [], Json.mkObj [("flow", Json.str "Echo-Text")]]] withApi)) ["echo-text", "twice"]
  expectError "two APIs" (read (bound [api "One" [op []], api "Two" [op []]] withApi)) ["One", "Two", "one API"]
  expectError "an API with no name" (read (bound [api "" [op []]] withApi)) ["name"]
  expectError "an API's name with a line break" (read (bound [api "a\nb" [op []]] withApi)) ["name"]
  expectError "an API's name of 81 characters" (read (bound [api (String.ofList (List.replicate 81 'a')) [op []]] withApi)) ["80"]
  expectError "a direction for another slot as the api" (read (binding [] (profile [("api", argparse)]))) ["api", "flow-bind-py:argparse"]
  check "the rows have fastapi, for an API" (Emit.rows.any (fun r => r.term == "flow-bind-py:fastapi" && r.slot == "api"))
  expectError "a field of an interface it doesn't have" (read (bound [(command "c" [op []]).setObjVal! "path" (.str "/x")] withCommand)) ["path"]
  expectError "a field of an operation it doesn't have" (read (bound [command "c" [op [("script", .str "x")]]] withCommand)) ["script"]
  expectError "an operation with no flow" (read (bound [command "c" [Json.mkObj [("content", .str "text")]]] withCommand)) ["flow"]
  expectError "content that is no name" (read (bound [command "c" [op [("content", .str "text)\nimport os")]]] withCommand)) ["content"]
  expectError "a plain field that is no name" (read (bound [command "c" [op [("plain", Json.mkObj [("Spoken", .str "a b")])]]] withCommand)) ["plain", "Spoken"]
  expectError "a failing ending listed twice" (read (failing ["A", "A"])) ["A", "twice"]
  expectError "a quiet handoff listed twice, whatever its case"
    (read (bound [command "c" [op [("quiet", .arr #[.str "Silent", .str "silent"])]]] withCommand)) ["silent", "twice"]
  expectError "a quiet handoff three deep" (read (bound [command "c" [op [("quiet", .arr #[.str "a/b/c"])]]] withCommand)) ["a/b/c"]
  expectError "a direction for another slot as the command" (read (binding [] (profile [("command", py "pep-8" "naming")]))) ["command", "flow-bind-py:pep-8"]
  check "the rows have argparse, for a command" (Emit.rows.any (fun r => r.term == "flow-bind-py:argparse" && r.slot == "command"))


/-- What the review of plan 3a found. -/
def runReview : IO Unit := do
  -- A name that reaches a docstring is a name, and can't end the docstring.
  let hostile := "a:b\"\"\"\nimport os\n\"\"\""
  expectError "a direction's term that is no term is refused"
    (read (binding [("bodies", Json.mkObj [("fetch", .arr #[term hostile "body" "instructed"])])])) ["term", "vocabulary:name"]
  expectError "so is one with a line break" (read (withProvides [("my.thing", term "a:b\nsecond" "provides" "instructed")])) ["term"]
  expectError "a binding's name that is no name is refused" (read (binding [("binding", .str hostile)])) ["binding", "name"]
  expectError "and a profile's" (read (binding [] (profile [("name", .str "python\nlibrary")]))) ["profile", "name"]
  check "a name of letters, digits, - and _ is taken" ((read (binding [("binding", .str "Echo_python-2")])).isOk)
  -- A determined direction answers only the interface its row says, whatever the file says.
  let lying := Json.mkObj [("term", .str "flow-bind-py:later-instant"), ("slot", .str "provides"), ("mode", .str "determined")]
  expectError "a row's direction for another interface, with no interface written"
    (read (withProvides [("regex.matches", lying)])) ["regex.matches", "flow-bind-py:later-instant", "zone.to_instant"]
  expectError "and with the wrong one written" (read (withProvides [("regex.matches", lying.setObjVal! "interface" (.str "regex.matches"))]))
    ["regex.matches", "flow-bind-py:later-instant", "zone.to_instant"]
  expectError "earlier-instant on another interface"
    (read (withProvides [("hash.sha256", py "earlier-instant" "provides")])) ["hash.sha256", "zone.to_instant"]
  -- An instructed direction has a reader only for a body and for an interface.
  for slot in ["language", "component", "naming", "layout", "tests"] do
    expectError s!"an instructed direction for {slot} would be ignored, so it is refused"
      (read (binding [] (profile [(slot, term "flow-bind-js:something" slot "instructed")]))) ["flow-bind-js:something", slot]
  -- Names the package has, though it doesn't export them
  let echoOf := fun (exports : List (String × List String)) => emitWith "examples/fading-echo.json" "echo-text" "fading_echo" exports
  for name in ["types", "bodies", "isinstance", "TypeError", "type", "Any"] do
    expectError s!"an export named {name}" (← echoOf [(name, ["echo-text", "echo-words"])]) [name]
  -- Two bindings with one digest give one package
  let one := (← echoOf [("echo", ["echo-text"]), ("words", ["echo-words"])]).toOption.getD []
  let other := (← echoOf [("words", ["echo-words"]), ("echo", ["echo-text"])]).toOption.getD []
  check "exports in another order give the same package" (!one.isEmpty && one == other)
  expectError "a body's directions under two keys that are one node"
    (read (binding [("bodies", Json.mkObj [("Fetch", .arr #[noNetwork]), ("fetch", .arr #[idempotent])])])) ["fetch", "twice"]
  check "the digest doesn't follow the order of the keys in the file"
    (digest (parse "{\"package\":\"p\",\"binding\":\"b\",\"profile\":{\"component\":{\"term\":\"flow-bind:library\",\"slot\":\"component\",\"mode\":\"determined\"},\"language\":{\"mode\":\"determined\",\"slot\":\"language\",\"term\":\"flow-bind-py:python-3-12\"}}}")
      == digest (parse "{\"profile\":{\"language\":{\"term\":\"flow-bind-py:python-3-12\",\"slot\":\"language\",\"mode\":\"determined\"},\"component\":{\"slot\":\"component\",\"term\":\"flow-bind:library\",\"mode\":\"determined\"}},\"binding\":\"b\",\"package\":\"p\"}")
      && (digest (parse "{\"package\":\"p\",\"binding\":\"b\",\"profile\":{\"component\":{\"term\":\"flow-bind:library\",\"slot\":\"component\",\"mode\":\"determined\"},\"language\":{\"mode\":\"determined\",\"slot\":\"language\",\"term\":\"flow-bind-py:python-3-12\"}}}")).length == 64)

end Tests.Binding
