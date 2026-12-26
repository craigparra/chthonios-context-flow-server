import Tests.Harness
import Tests.Review
import Tests.Command
import Emit
open Tests Flow

/-! `flow emit`: the digest, the Python names, the code, the fixtures and the package. -/
namespace Tests.Emit
open Tests.Review (flowsOf)
open Tests.Command (parse)

def loaded (src : String) : Except String (List Flow) := loadFlows (parse src)

def runDigest : IO Unit := do
  expectEq "sha256 of nothing" (Emit.sha256Text "")
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  expectEq "sha256 of abc" (Emit.sha256Text "abc")
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  expectEq "sha256 of two blocks" (Emit.sha256Text "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
  expectEq "sha256 of a thousand a" (Emit.sha256Text (String.ofList (List.replicate 1000 'a')))
    "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
  expectEq "sha256 of text outside ASCII is of its UTF-8" (Emit.sha256Text "é☃")
    "85336da7a98ef7c782aec8005e1de5f7488ec5911969cc570a4a83bb339f97ed"
  let types := (loaded "{\"flows\":[{\"name\":\"f\",\"start\":\"h\",\"types\":\"type Words = { words: List Text }\",\"nodes\":[{\"name\":\"h\",\"kind\":\"handoff\",\"in\":\"Words\"}]}]}").map
    (fun fs => fs.flatMap (fun f => f.types.map (·.1)))
  expectEq "a flow keeps the names of its declared types" types.toOption (some ["Words"])
  expectEq "the digest ignores key order and spacing"
    (Emit.digestOf (parse "{\"b\": 1, \"a\": [1, 2]}")) (Emit.digestOf (parse "{\"a\":[1,2],\"b\":1}"))
  check "and tells two graphs apart" (Emit.digestOf (parse "{\"a\":1}") != Emit.digestOf (parse "{\"a\":2}"))

def flowWith (types nodes : String) : String :=
  "{\"flows\":[{\"name\":\"f\",\"start\":\"a\",\"types\":\"" ++ types ++ "\",\"nodes\":[" ++ nodes ++ "]}]}"
def handoff (name ty : String) : String := "{\"name\":\"" ++ name ++ "\",\"kind\":\"handoff\",\"in\":\"" ++ ty ++ "\"}"

/-- The names of the classes and aliases, in order, or the refusal. -/
def classNames (src : String) : Except String (List String) := do
  let nm ← Emit.Py.Named.build (← loaded src)
  pure (nm.classes.map (fun c => String.ofList (((c.getD 1 "").toList.drop 6).dropLast)) ++ nm.aliases)

def has (text part : String) : Bool := (text.splitOn part).length > 1

def runNames : IO Unit := do
  let echo ← flowsOf "examples/fading-echo.json"
  let nm := (Emit.Py.Named.build echo).toOption.getD {}
  expectEq "the echo's classes, named by role in the file's order, each after what it holds"
    (nm.classes.map (fun c => (c.getD 1 "")))
    ["class FadeInput:", "class EchoedValue:", "class Echoed:", "class JoinInput:", "class SpokenValue:",
     "class Spoken:", "class SplitTextInput:", "class Pieces:"]
  check "a case wraps its payload" (has nm.typesModule "class Echoed:\n    value: EchoedValue\n")
  check "the same structure shares a class" (has nm.typesModule "class Pieces:\n    value: FadeInput\n")
  check "an optional is the type or None"
    (has nm.typesModule "class SplitTextInput:\n    text: str\n    delimiter: str | None\n    separator: str | None\n")
  check "a list is a list" (has nm.typesModule "    words: list[str]\n")
  expectEq "a declared name wins over a role"
    (classNames (flowWith "type Words = { words: List Text }" (handoff "a" "{ words: List Text }"))).toOption
    (some ["Words"])
  expectEq "a field Python keeps for itself gets a line after it, and a case too"
    ((Emit.Py.Named.build <$> loaded (flowWith "type T = | None | Go { from: Int }" (handoff "a" "T"))).toOption.bind
      (·.toOption) |>.map (fun nm => (has nm.typesModule "class None_:\n    pass", has nm.typesModule "    from_: int",
        nm.aliases)))
    (some (true, true, ["T = None_ | Go"]))
  expectEq "two types that want one name"
    (classNames (flowWith "type AInput = { z: Int }" (handoff "a" "{ x: { y: Int } }"))).toOption
    (some ["AInput", "AInput2X", "AInput2"])
  expectEq "an optional of Json is a Json or None, for JSON's null is a Json"
    ((do pure (← Emit.Py.Named.build (← loaded (flowWith "" (handoff "a" "{ x: Json? }")))).classes).toOption)
    (some [["@dataclass(frozen=True)", "class AInput:", "    x: Json | None"]])
  expectEq "a scalar type is a name of the runtime, which the package then holds"
    ((do
      let nm ← Emit.Py.Named.build (← loaded (flowWith "" (handoff "a" "{ x: Decimal, y: Bytes, z: UInt8? }")))
      pure (nm.classes, nm.scalarNames)).toOption)
    (some ([["@dataclass(frozen=True)", "class AInput:", "    x: Decimal", "    y: bytes", "    z: UInt8 | None"]], ["Decimal", "UInt8"]))
  expectError "two nodes with one Python name are refused"
    (classNames (flowWith "" (handoff "a-b" "Int" ++ "," ++ handoff "a_b" "Int"))) ["a-b", "a_b"]
  expectEq "a Python literal holds the text exactly" (Emit.Py.pyString "a\"b\\c\né☃😀")
    "\"a\\\"b\\\\c\\n\\u00e9\\u2603\\U0001f600\""
  expectEq "snake" (Emit.snake "split-text", Emit.snake "startsWith", Emit.snake "9lives") ("split_text", "starts_with", "n9lives")
  expectEq "camel" (Emit.camel "split-text", Emit.camel "echo_words") ("SplitText", "EchoWords")

def fnNode (name inTy outTy transform : String) : String :=
  (Lean.Json.mkObj [("name", .str name), ("kind", .str "function"), ("in", .str inTy), ("out", .str outTy),
    ("ends", .arr #[.str "Done"]), ("transform", .str transform)]).compress

/-- One flow, `f`, of the given nodes, the first its start. -/
def flowOf (nodes : List String) (types : String := "") : String :=
  "{\"flows\":[{\"name\":\"f\",\"start\":\"a\",\"types\":" ++ (Lean.Json.str types).compress ++ ",\"nodes\":["
    ++ ",".intercalate nodes ++ "]}]}"

/-- The Python of one node of a file's flows. -/
def pyNode (flows : List Flow) (flow node : String) : Except String String := do
  let f ← (findFlow flows flow).elim (.error s!"no flow {flow}") .ok
  let n ← (f.node? node).elim (.error s!"no node {node}") .ok
  let ((lines, _), _) ← (do Emit.Py.nameAll flows; Emit.Py.nodeFunction f n : Emit.Py.M _).run {}
  pure ("\n".intercalate lines)

def pyOf (inTy outTy transform : String) (types : String := "") : Except String String := do
  pyNode (← loaded (flowOf [fnNode "a" inTy outTy transform] types)) "f" "a"

/-- Passes when the Python is `want`. A failure prints both as text, so they can be read. -/
def expectPy (name : String) (got : Except String String) (want : String) : IO Unit := do
  match got with
  | .ok text =>
    if text == want then check name true
    else do
      check name false
      IO.println s!"--- got\n{text}\n--- want\n{want}\n---"
  | .error e => do
    check name false
    IO.println s!"  refused: {e}"

def runExpr : IO Unit := do
  let echo ← flowsOf "examples/fading-echo.json"
  expectPy "fade is a loop over the words" (pyNode echo "echo-words" "fade") (
    "def fade(input: FadeInput) -> Echoed:\n" ++
    "    acc = EchoedValue(full=\"\", seen=0, lines=[])\n" ++
    "    for w in input.words:\n" ++
    "        full = w if acc.seen == 0 else acc.full + input.joiner + w\n" ++
    "        acc = EchoedValue(full=full, seen=acc.seen + 1, lines=acc.lines if len(w) == 0 else [full] + acc.lines)\n" ++
    "    return Echoed(acc)")
  expectPy "join is a loop over the lines" (pyNode echo "echo-words" "join") (
    "def join(input: JoinInput) -> Spoken:\n" ++
    "    acc = SpokenValue(text=\"\", lines=0)\n" ++
    "    for l in input.lines:\n" ++
    "        acc = SpokenValue(text=l if acc.lines == 0 else acc.text + input.separator + l, lines=acc.lines + 1)\n" ++
    "    return Spoken(acc)")
  expectPy "split-text takes its defaults and splits" (pyNode echo "echo-text" "split-text") (
    "def split_text(input: SplitTextInput) -> Pieces:\n" ++
    "    joiner = input.delimiter if input.delimiter is not None else \" \"\n" ++
    "    return Pieces(FadeInput(joiner=joiner, separator=input.separator if input.separator is not None else \"\\n\", words=split(input.text, joiner)))")
  expectPy "a name bound twice gets a second Python name"
    (pyOf "{ xs: List Int }" "| Done { n: Int }"
      "Done({ n: fold(in.xs, 0, acc, x => acc + x) * fold(in.xs, 1, acc, x => let acc = acc + x in acc) })")
    ("def a(input: AInput) -> Done:\n" ++
      "    acc = 0\n" ++
      "    for x in input.xs:\n" ++
      "        acc = acc + x\n" ++
      "    acc_2 = 1\n" ++
      "    for x_2 in input.xs:\n" ++
      "        acc_3 = acc_2 + x_2\n" ++
      "        acc_2 = acc_3\n" ++
      "    return Done(DoneValue(n=acc * acc_2))")
  expectPy "a let inside a filter makes it a loop, and inside a map too"
    (pyOf "{ xs: List Int }" "| Done { ys: List Int }"
      "Done({ ys: map(filter(in.xs, x => let y = x * 2 in y < 10), x => let z = x - 1 in z) })")
    ("def a(input: AInput) -> Done:\n" ++
      "    kept = []\n" ++
      "    for x in input.xs:\n" ++
      "        y = x * 2\n" ++
      "        if y < 10:\n" ++
      "            kept.append(x)\n" ++
      "    mapped = []\n" ++
      "    for x_2 in kept:\n" ++
      "        z = x_2 - 1\n" ++
      "        mapped.append(z)\n" ++
      "    return Done(DoneValue(ys=mapped))")
  expectPy "an if whose branch needs a statement is an if statement"
    (pyOf "{ xs: List Int }" "| Done { n: Int }" "Done({ n: if length(in.xs) == 0 then 0 else let y = 2 in y })")
    ("def a(input: AInput) -> Done:\n" ++
      "    if len(input.xs) == 0:\n" ++
      "        chosen = 0\n" ++
      "    else:\n" ++
      "        y = 2\n" ++
      "        chosen = y\n" ++
      "    return Done(DoneValue(n=chosen))")
  expectPy "parentheses only where Python needs them"
    (pyOf "{ a: Int, b: Bool }" "| Done { n: Int, ok: Bool }"
      "Done({ n: (in.a + 1) * (in.a - (2 - 3)) + -1, ok: (not (in.b and (in.a < 1 or in.b))) == (in.a <= 2) })")
    ("def a(input: AInput) -> Done:\n" ++
      "    return Done(DoneValue(n=(input.a + 1) * (input.a - (2 - 3)) + -1, ok=(not (input.b and (input.a < 1 or input.b))) == (input.a <= 2)))")
  expectPy "comprehensions, all, any, a list and a case that carries nothing"
    (pyOf "{ xs: List Int }" "| Done | More { ys: List Bool, every: Bool, one: Text? }"
      "if any(in.xs, x => x == 0) then Done else More({ ys: map(in.xs, x => 0 < x) ++ [true], every: all(in.xs, x => 0 < x), one: none })")
    ("def a(input: AInput) -> AOutput:\n" ++
      "    return Done() if any(x == 0 for x in input.xs) else More(MoreValue(ys=[0 < x_2 for x_2 in input.xs] + [True], every=all(0 < x_3 for x_3 in input.xs), one=None))")
  expectPy "a text literal survives"
    (pyOf "{ }" "| Done { t: Text }" "Done({ t: \"a\\\"b\\nc\\\\dé\" })")
    ("def a(input: AInput) -> Done:\n    return Done(DoneValue(t=\"a\\\"b\\nc\\\\d\\u00e9\"))")
  expectPy "a name Python keeps for itself is changed, and a field too"
    (pyOf "{ from: Int }" "| Done { len: Int }" "let len = in.from in let class = len in Done({ len: class })")
    ("def a(input: AInput) -> Done:\n    len_2 = input.from_\n    class_2 = len_2\n    return Done(DoneValue(len=class_2))")
  expectEq "a match on an optional asks whether it is None, and a name nothing reads isn't bound"
    (pyOf "{ t: Text? }" "| Done { t: Text }" "Done({ t: match in.t { none n => \"\" some s => s } })").toOption
    (some "def a(input: AInput) -> Done:\n    if input.t is None:\n        matched = \"\"\n    else:\n        s = input.t\n        matched = s\n    return Done(DoneValue(t=matched))")
  check "a match on anything but a name holds it first, and a case that carries nothing can still be read"
    (((pyOf "{ t: Text?, b: Bool }" "| Done { same: Bool }" "Done({ same: match (if in.b then in.t else none) { none n => n == {} some s => false } })").map
      (fun (py : String) => has py "    subject = input.t if input.b else None\n" && has py "    if subject is None:\n        n = " && has py "        s = subject\n")).toOption == some true)
  check "a provided call is a call of provided"
    (((pyOf "{ t: Text }" "| Done { b: Bool }" "Done({ b: regex.matches(\"a\", in.t) })").map
      (fun (py : String) => has py "    answer = provided.regex_matches(\"a\", input.t)\n")).toOption == some true)
  check "a scalar literal is its type's of"
    (((pyOf "{ }" "| Done { b: Bool }" "Done({ b: Date \"2026-12-23\" == Date \"2026-12-23\" })").map
      (fun (py : String) => has py "return Done(DoneValue(b=Date.of(\"2026-12-23\") == Date.of(\"2026-12-23\")))")).toOption == some true)

/-- A flow's module, or the refusal. -/
def moduleOf (flows : List Flow) (flow : String) : Except String String := do
  let f ← (findFlow flows flow).elim (.error s!"no flow {flow}") .ok
  let ((text, _), _) ← (do Emit.Py.nameAll flows; Emit.Py.flowModule flows f : Emit.Py.M _).run {}
  pure text

def edgeJson (name src case dst bind : String) (more : List (String × Lean.Json) := []) : String :=
  (Lean.Json.mkObj ([("name", .str name), ("from", .str src), ("case", .str case), ("to", .str dst), ("bind", .str bind)] ++ more)).compress

def graph (nodes edges : List String) : String :=
  "{\"flows\":[{\"name\":\"f\",\"start\":\"a\",\"nodes\":[" ++ ",".intercalate nodes ++ "],\"edges\":["
    ++ ",".intercalate edges ++ "]}]}"

def runRun : IO Unit := do
  let echo ← flowsOf "examples/fading-echo.json"
  let words := (moduleOf echo "echo-words").toOption.getD ""
  let text := (moduleOf echo "echo-text").toOption.getD ""
  check "a module imports what it uses, in order" (has words
    ("from __future__ import annotations\n\nfrom ._runtime import Ended, Goto, HandedOff, NoEdge, Rest\n" ++
     "from .types import Echoed, EchoedValue, FadeInput, JoinInput, Spoken, SpokenValue\n\n\ndef fade("))
  check "the edges of a case, each behind its guard" (has words (
    "def _edges_of_fade(input: FadeInput, output: Echoed) -> list[str]:\n" ++
    "    edges = []\n" ++
    "    match output:\n" ++
    "        case Echoed(out):\n" ++
    "            if 0 < len(out.lines):\n" ++
    "                edges.append(\"speak\")\n" ++
    "            if len(out.lines) <= 0:\n" ++
    "                edges.append(\"nothing-to-say\")\n" ++
    "    return edges\n"))
  check "a node follows the one edge that holds, to a node or to a handoff" (has words (
    "def _at_fade(input: FadeInput) -> Rest | Goto:\n" ++
    "    output = fade(input)\n" ++
    "    edges = _edges_of_fade(input, output)\n" ++
    "    if edges == [\"speak\"]:\n" ++
    "        return Goto(_at_join, _bind_speak(input, output))\n" ++
    "    if edges == [\"nothing-to-say\"]:\n" ++
    "        return HandedOff(\"echo-words\", \"silent\", _bind_nothing_to_say(input, output))\n" ++
    "    return NoEdge(\"echo-words\", \"fade\", output, edges)\n"))
  check "a node whose every case ends, ends" (has words (
    "def _at_join(input: JoinInput) -> Rest | Goto:\n" ++
    "    output = join(input)\n" ++
    "    return Ended(\"echo-words\", \"join\", \"Spoken\", output.value)\n"))
  check "run starts at the start" (has words (
    "def run(input: FadeInput) -> Rest:\n" ++
    "    \"\"\"Runs echo-words from its start, fade, until the run rests.\"\"\"\n" ++
    "    step = _at_fade(input)\n" ++
    "    while isinstance(step, Goto):\n" ++
    "        step = step.at(step.input)\n" ++
    "    return step\n"))
  check "a flow node runs the other module, and takes its ending as its own output" (has text (
    "def _at_echo(input: FadeInput) -> Rest | Goto:\n" ++
    "    rest = _echo_words.run(input)\n" ++
    "    match rest:\n" ++
    "        case Ended(case=\"Spoken\", value=value):\n" ++
    "            output = Spoken(value)\n" ++
    "        case _:\n" ++
    "            return rest\n" ++
    "    return Ended(\"echo-text\", \"echo\", \"Spoken\", output.value)\n"))
  check "and imports it, and the runtime it calls" (has text
    "from . import echo_words as _echo_words\nfrom ._runtime import Ended, Goto, NoEdge, Rest, split\n")
  check "an edge with no guard holds always" (has text (
    "        case Pieces():\n" ++
    "            edges.append(\"say\")\n"))
  expectEq "a flow that starts at a handoff hands off"
    ((do moduleOf (← loaded (graph [handoff "a" "Int"] [])) "f").map (fun t => has t
      "def run(input: int) -> Rest:\n    \"\"\"Runs f from its start, a, until the run rests.\"\"\"\n    return HandedOff(\"f\", \"a\", input)\n")).toOption
    (some true)

def runCodec : IO Unit := do
  let echo ← flowsOf "examples/fading-echo.json"
  let codec := (do
    let (_, nm) ← (do Emit.Py.nameAll echo; for f in echo do let _ ← Emit.Py.flowModule echo f : Emit.Py.M Unit).run {}
    Emit.Py.codecModule nm echo).toOption.getD ""
  check "a record reads each field, and an optional one may be left out" (has codec (
    "def split_text_input_from_json(j: Any, path: str = \"$\") -> SplitTextInput:\n" ++
    "    o = _object(j, path)\n" ++
    "    return SplitTextInput(\n" ++
    "        text=_field(o, \"text\", path, _text),\n" ++
    "        delimiter=_optional_field(o, \"delimiter\", path, _text),\n" ++
    "        separator=_optional_field(o, \"separator\", path, _text),\n" ++
    "    )\n"))
  check "a record writes each field" (has codec (
    "def echoed_value_to_json(v: EchoedValue) -> Any:\n" ++
    "    return {\"full\": v.full, \"seen\": _int_json(v.seen), \"lines\": v.lines}\n"))
  check "a case is its tag and its value" (has codec (
    "def echoed_to_json(v: Echoed) -> Any:\n    return {\"tag\": \"Echoed\", \"value\": echoed_value_to_json(v.value)}\n"))
  check "the tables name each node by its flow" (has codec
    "    (\"echo-words\", \"silent\"): fade_input_from_json,\n")
  check "an ending's value has its own writer" (has codec
    "    (\"echo-text\", \"echo\", \"Spoken\"): spoken_value_to_json,\n")
  let codecOf := fun (src : String) => do
    let fs ← loaded src
    let (_, nm) ← (do Emit.Py.nameAll fs; for f in fs do let _ ← Emit.Py.flowModule fs f : Emit.Py.M Unit).run {}
    Emit.Py.codecModule nm fs
  let many := (codecOf (flowOf [fnNode "a" "{ xs: List Int? }" "| Done | More { n: Int }" "if length(in.xs) == 0 then Done else More({ n: 1 })"])).toOption.getD ""
  check "a union reads by its tag" (has many (
    "    o = _tagged(j, path, (\"Done\", \"More\",))\n" ++
    "    match o[\"tag\"]:\n" ++
    "        case \"Done\":\n" ++
    "            return done_from_json(j, path)\n"))
  check "a list of optionals reads each" (has many "xs=_field(o, \"xs\", path, _list_of(_optional(_int))),")
  check "and writes each" (has many "\"xs\": _list_json(_optional_json(_int_json))(v.xs)")
  check "a case that carries nothing is its tag alone" (has many "    return {\"tag\": \"Done\"}\n")

def casesOf (j : Lean.Json) : List Lean.Json := ((j.getObjValAs? (Array Lean.Json) "cases").toOption.getD #[]).toList
def strOf (j : Lean.Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def valOf (j : Lean.Json) (k : String) : Lean.Json := (j.getObjVal? k).toOption.getD .null

def noNode : Node :=
  { name := "", kind := NodeKind.handoff, inTy := Ty.unit, out := Fields.nil, ends := [], transform := Option.none,
    ensures := Option.none, examples := [], badExamples := [], gathers := Option.none, sub := Option.none }
def noFlow : Flow := { name := "", start := "", nodes := [], edges := [] }
def flowIn (flows : List Flow) (name : String) : Flow := (findFlow flows name).getD noFlow
def nodeIn (f : Flow) (name : String) : Node := (f.node? name).getD noNode

def runFixtureTests : IO Unit := do
  let echo ← flowsOf "examples/fading-echo.json"
  let words := flowIn echo "echo-words"
  let text := flowIn echo "echo-text"
  let fadeFx := Emit.nodeFixtures words (nodeIn words "fade")
  let fade := fadeFx.json
  let fadeMissing := fadeFx.missing
  let edges := (casesOf fade).map (fun c => strOf c "edge")
  check "fade has a case for each edge" (edges.contains "speak" && edges.contains "nothing-to-say")
  expectEq "and nothing is missing" fadeMissing []
  let split := (Emit.nodeFixtures text (nodeIn text "split-text")).json
  let twice := (casesOf split).filter (fun c => strOf (valOf c "in") "text" == "one  two three")
  expectEq "split-text has the text with the delimiter twice running, and the empty word it leaves"
    (twice.map (fun c => (valOf (valOf (valOf c "out") "value") "words").compress))
    ["[\"one\",\"\",\"two\",\"three\"]"]
  check "and a text outside ASCII, with a combining mark and a character beyond U+FFFF"
    ((casesOf split).any (fun c => strOf (valOf c "in") "text" == "é ☃é𝄞"))
  -- Every expected value is what the commands give.
  for (f, n, fx) in [(words, "fade", fade), (text, "split-text", split)] do
    for c in casesOf fx do
      let step := (stepRequest echo f.name n (valOf c "in")).toOption.getD .null
      expectEq s!"{n} {strOf c "name"}: the output and the edge are flow step's"
        ((valOf c "out").compress, (valOf c "edge").compress) ((valOf step "output").compress, (valOf step "edge").compress)
  for f in [words, text] do
    let (runs, _, missing) := Emit.runFixtures echo f
    expectEq s!"{f.name}: no run is missing" missing []
    check s!"{f.name}: there are runs" (!(casesOf runs).isEmpty)
    for c in casesOf runs do
      let run := (runRequest echo f.name (valOf c "in") none).toOption.getD .null
      expectEq s!"{f.name} {strOf c "name"}: the rest is flow run's" (valOf c "rest").compress (valOf run "rest").compress
  let rests := (casesOf (Emit.runFixtures echo text).1).map (fun c => (valOf c "rest").compress)
  check "the runs of echo-text end and hand off"
    (rests.any (fun r => has r "\"ended\":\"echo\"") && rests.any (fun r => has r "\"handedOff\":\"silent\""))
  expectEq "the same call gives the same text" (Emit.nodeFixtures words (nodeIn words "fade")).json.pretty fade.pretty
  -- An edge nothing takes is missing, and said to be.
  let never := (loaded (graph [fnNode "a" "Int" "| Done | Go" "if in == in then Done else Go", handoff "h" "Int"]
    [edgeJson "never" "a" "Go" "h" "in"])).toOption.getD []
  let f := flowIn never "f"
  expectEq "an edge no input takes is listed as missing"
    ((Emit.nodeFixtures f (nodeIn f "a")).missing.map (fun m => (m.node, m.what))) [("a", "edge never"), ("a", "case Go")]
  -- An edge only a larger input takes is found past the boundaries.
  let far := (loaded (graph [fnNode "a" "Int" "| Done | Go" "if in == 3 then Go else Done", handoff "h" "Int"]
    [edgeJson "three" "a" "Go" "h" "in"])).toOption.getD []
  let g := flowIn far "f"
  let gx := Emit.nodeFixtures g (nodeIn g "a")
  let fx := gx.json
  let miss := gx.missing
  expectEq "an edge past the boundaries gets a case of its own"
    ((casesOf fx).filter (fun c => strOf c "edge" == "three") |>.map (fun c => (strOf c "name", (valOf c "in").compress)), miss)
    ([("edge-three", "3")], [])
  expectEq "a record varies one field at a time, then all"
    ((Emit.boundary [] (Ty.recordOf [("a", .bool), ("b", .int)])).map (fun v => (v.toJson (Ty.recordOf [("a", .bool), ("b", .int)])).compress))
    ["{\"a\":true,\"b\":0}", "{\"a\":false,\"b\":0}", "{\"a\":true,\"b\":1}", "{\"a\":true,\"b\":-1}", "{\"a\":false,\"b\":-1}"]

def readFile (path : String) : IO Lean.Json := do
  pure ((Lean.Json.parse (← IO.FS.readFile path)).toOption.getD .null)

def echoBinding : Emit.Binding := { package := "fading_echo" }

def runPackage : IO Unit := do
  let file ← readFile "examples/fading-echo.json"
  let echo ← flowsOf "examples/fading-echo.json"
  let files := (Emit.package file echo "echo-text" echoBinding "sound").toOption.getD []
  expectEq "the echo's package has the design's files" (files.map (·.path))
    ["flow-directions.json", "flow-manifest.json", "pyproject.toml", "src/fading_echo/__init__.py", "src/fading_echo/_runtime.py",
     "src/fading_echo/codec.py", "src/fading_echo/echo_text.py", "src/fading_echo/echo_words.py",
     "src/fading_echo/types.py", "tests/fixtures/echo-text/nodes/split-text.json", "tests/fixtures/echo-text/run.json",
     "tests/fixtures/echo-words/nodes/fade.json", "tests/fixtures/echo-words/nodes/join.json",
     "tests/fixtures/echo-words/run.json", "tests/fixtures/reads.json", "tests/test_echo_text.py",
     "tests/test_echo_words.py", "tests/test_reads.py"]
  let manifest := (files.find? (·.path == "flow-manifest.json")).map (fun f => (Lean.Json.parse f.content).toOption.getD .null) |>.getD .null
  let listed := ((manifest.getObjValAs? (Array Lean.Json) "files").toOption.getD #[]).toList.map (fun j => (strOf j "path", strOf j "sha256"))
  expectEq "the manifest lists every other file with the hash of its content" listed
    ((files.filter (·.path != "flow-manifest.json")).map (fun f => (f.path, Emit.sha256Text f.content)))
  expectEq "and says what it was made from"
    (strOf manifest "digest", strOf manifest "generator", strOf manifest "verdict", (valOf manifest "missing").compress)
    (Emit.digestOf file, Emit.version, "sound", "[]")
  expectEq "the same call gives the same files" (Emit.package file echo "echo-text" echoBinding "sound").toOption (some files)
  let header := Emit.Py.headerLine (Emit.digestOf file)
  check "every Python and TOML file starts with the header"
    (files.all (fun f => f.path.endsWith ".json" || f.content.startsWith (header ++ "\n")))
  check "and every JSON file says it is generated"
    (files.all (fun f => !f.path.endsWith ".json" || has f.content "\"generated\""))
  check "the header names the digest and the version" (has header (Emit.digestOf file) && has header Emit.version)
  let runtime := ((files.find? (·.path == "src/fading_echo/_runtime.py")).map (·.content)).getD ""
  check "the runtime has what the package calls" (has runtime "def split(")
  check "and nothing it doesn't" (!has runtime "def default(")
  let inner := (Emit.package file echo "echo-words" { package := "words" } "sound").toOption.getD []
  check "a flow that runs no other is emitted alone"
    (inner.any (·.path == "src/words/echo_words.py") && !inner.any (fun f => has f.path "echo_text"))
  let test := ((files.find? (·.path == "tests/test_echo_words.py")).map (·.content)).getD ""
  check "a test for each fixture, by name"
    (has test "    def test_boundary_0(self) -> None:\n        self.check(\"boundary-0\")\n" && has test "class FadeTest(" && has test "class RunTest(")
  let order ← flowsOf "examples/order.json"
  let orderFile ← readFile "examples/order.json"
  let orderName := (order.head?.map (·.name)).getD ""
  check "the order is emitted, now that every operation has Python"
    (((Emit.package orderFile order orderName { package := "order" } "sound").map (fun (fs : List Emit.File) =>
      fs.any (fun f => f.path == "src/order/order_total.py" && has f.content "round_decimal("))).toOption == some true)
  expectError "a flow the file doesn't have" (Emit.package file echo "nope" echoBinding "sound") ["no flow nope"]
  -- The binding
  expectEq "the default binding is named after the file"
    (Emit.Binding.read "examples/fading-echo.json" none).toOption (some echoBinding)
  expectError "nor one Python keeps for itself" (Emit.Binding.read "class.json" none) ["class"]

/-- Every file under `dir`, as a path from it, but Python's caches. -/
partial def filesUnder (dir : System.FilePath) (before : String := "") : IO (List String) := do
  let mut out : List String := []
  for entry in (← dir.readDir).qsort (fun a b => a.fileName < b.fileName) do
    if entry.fileName == "__pycache__" then continue
    if ← entry.path.isDir then out := out ++ (← filesUnder entry.path (before ++ entry.fileName ++ "/"))
    else out := out ++ [before ++ entry.fileName]
  return out

def runWrite : IO Unit := do
  let dir : System.FilePath := "/tmp/flow-emit-test"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  let a : Emit.File := ⟨"a.py", "one\n", false⟩
  let b : Emit.File := ⟨"deep/b.json", "{}\n", false⟩
  let manifest := fun (paths : List String) => (⟨"flow-manifest.json",
    (Lean.Json.mkObj [("files", .arr (paths.map (fun p => Lean.Json.mkObj [("path", .str p)])).toArray)]).compress, false⟩ : Emit.File)
  expectEq "a first write writes everything" (← Emit.writeOut dir [a, b, manifest ["a.py", "deep/b.json"]]) (3, 0, 0, 0)
  expectEq "a second writes nothing" (← Emit.writeOut dir [a, b, manifest ["a.py", "deep/b.json"]]) (0, 3, 0, 0)
  IO.FS.writeFile (dir / "mine.txt") "kept"
  IO.FS.writeFile (dir / "a.py") "edited by hand\n"
  expectEq "an edited file is written again, a file no longer listed goes"
    (← Emit.writeOut dir [a, manifest ["a.py"]]) (2, 0, 1, 0)
  expectEq "the edit is gone" (← IO.FS.readFile (dir / "a.py")) "one\n"
  expectEq "the stale file is gone" (← (dir / "deep/b.json").pathExists) false
  expectEq "a file the generator never wrote stays" (← IO.FS.readFile (dir / "mine.txt")) "kept"
  -- From the review of plan 2c: a file that is there and that the last emit didn't write is someone's own.
  let said ← (do let _ ← Emit.writeOut dir [⟨"a.py", "two\n", false⟩, ⟨"mine.txt", "generated", false⟩, manifest ["a.py", "mine.txt"]]; pure "")
    <|> pure "refused"
  expectEq "a file the last emit didn't write isn't written over" (said, ← IO.FS.readFile (dir / "mine.txt")) ("refused", "kept")
  expectEq "and nothing else is written then" (← IO.FS.readFile (dir / "a.py")) "one\n"
  IO.FS.writeFile (dir / "same.txt") "same"
  expectEq "a file that is there with the same bytes is left, and is the package's from then on"
    (← Emit.writeOut dir [a, ⟨"same.txt", "same", false⟩, manifest ["a.py", "same.txt"]]) (1, 2, 0, 0)
  expectEq "so that it goes when the package no longer has it" (← Emit.writeOut dir [a, manifest ["a.py"]]) (1, 1, 1, 0)
  -- A manifest that lists a path outside the folder removes nothing there.
  IO.FS.writeFile "/tmp/flow-emit-outside.txt" "safe"
  IO.FS.writeFile (dir / "flow-manifest.json") "{\"files\":[{\"path\":\"../flow-emit-outside.txt\"},{\"path\":\"/tmp/flow-emit-outside.txt\"}]}"
  let _ ← Emit.writeOut dir [a, manifest ["a.py"]]
  expectEq "a manifest can't make the write remove a file outside the folder"
    (← IO.FS.readFile "/tmp/flow-emit-outside.txt") "safe"
  let refused ← (do let _ ← Emit.writeOut dir [⟨"../escape.py", "x", false⟩]; pure false) <|> pure true
  check "a file outside the folder isn't written" (refused && !(← System.FilePath.pathExists "/tmp/escape.py"))
  expectEq "safe paths" (["a/b.py", "../a", "/a", "a//b", "a/./b", ""].map Emit.safePath) [true, false, false, false, false, false]
  expectError "a node whose name isn't a file's name is refused"
    (do
      let src := graph [fnNode "a" "Int" "| Done" "Done"] []
      let fs ← loaded (src.replace "\"name\":\"a\"" "\"name\":\"../a\"" |>.replace "\"start\":\"a\"" "\"start\":\"../a\"")
      Emit.package (parse src) fs "f" { package := "p" } "sound")
    ["../a", "path"]

/-- What the review found: names that met, fixtures that held too little, refusals that didn't say where. -/
def runReview : IO Unit := do
  let echo ← flowsOf "examples/fading-echo.json"
  let words := flowIn echo "echo-words"
  let fade := (Emit.nodeFixtures words (nodeIn words "fade")).json
  let speaks := (casesOf fade).filter (fun c => strOf c "edge" == "speak")
  check "a case that takes an edge holds what the bind gives the next node"
    (!speaks.isEmpty && speaks.all (fun c => strOf (valOf c "next") "node" == "join"
      && (valOf (valOf (valOf c "next") "input") "lines").compress == (valOf (valOf (valOf c "out") "value") "lines").compress))
  check "the module has a function for each bind, and a table of them" (
    let m := (moduleOf echo "echo-words").toOption.getD ""
    has m "def _bind_speak(input: FadeInput, output: Echoed) -> JoinInput:\n    out = output.value\n    return JoinInput(separator=input.separator, lines=out.lines)\n"
      && has m "_BINDS = {\n    \"speak\": _bind_speak,\n    \"nothing-to-say\": _bind_nothing_to_say,\n}\n")
  -- A case only a larger input gives gets a fixture of its own, and the flow's runs start from it too.
  let far := (loaded (graph [fnNode "a" "Int" "| Done | Go" "if in == 3 then Go else Done", handoff "h" "Int"]
    [edgeJson "three" "a" "Go" "h" "in"])).toOption.getD []
  let g := flowIn far "f"
  check "a flow's runs start from the inputs its start node's fixtures found"
    ((casesOf (Emit.runFixtures far g).1).any (fun c => (valOf c "in").compress == "3" && has (valOf c "rest").compress "handedOff"))
  let rare := (loaded (flowOf [fnNode "a" "Int" "| Done | Three | Never" "if in == 3 then Three else Done"])).toOption.getD []
  let r := Emit.nodeFixtures (flowIn rare "f") (nodeIn (flowIn rare "f") "a")
  expectEq "a case past the boundaries gets a fixture, and one nothing gives is missing"
    (((casesOf r.json).map (fun c => strOf c "name")).filter (·.startsWith "case-"), r.missing.map (·.what))
    (["case-Three"], ["case Never"])
  -- Names
  let named := fun (name : String) => (do pyNode (← loaded (flowOf [fnNode name "Int" "| Done" "Done"] |>.replace "\"start\":\"a\"" ("\"start\":\"" ++ name ++ "\""))) "f" name)
  for (name, fn) in [("run", "run_"), ("split", "split_"), ("default", "default_"), ("codec", "codec_"), ("json", "json_")] do
    expectEq s!"a node called {name} doesn't take a name the module has" ((named name).map (fun t => has t s!"def {fn}(input: int)")).toOption (some true)
  expectEq "two fields that would share a Python name, and one Python would mangle"
    (Emit.Py.pyFields (Fields.ofList [("class", .int), ("class_", .int), ("__x", .int), ("value", .int)]))
    [("class", "class_"), ("class_", "class__"), ("__x", "f__x"), ("value", "value")]
  expectPy "a field is read by its Python name"
    (pyOf "{ class: Int, class_: Int, __x: Int }" "| Done { __x: Int }" "Done({ __x: in.class + in.class_ + in.__x })")
    "def a(input: AInput) -> Done:\n    return Done(DoneValue(f__x=input.class_ + input.class__ + input.f__x))"
  expectError "two edges with one Python name are refused"
    (do moduleOf (← loaded (graph [fnNode "a" "Int" "| Done | Go" "if in == 0 then Done else Go", handoff "h" "Int"]
      [edgeJson "x-y" "a" "Go" "h" "in" [("guard", .str "0 < in")], edgeJson "x_y" "a" "Go" "h" "in" [("guard", .str "in < 0")]])) "f")
    ["x-y", "_bind_x_y"]
  expectEq "test classes and methods are each their own"
    (Emit.distinct ["A1Test", "A1Test", "RunTest"] ["RunTest"], Emit.distinct ["test_x_y", "test_x_y"])
    (["A1Test", "A1Test_2", "RunTest_2"], ["test_x_y", "test_x_y_2"])
  expectError "a package named as a module of Python's library is refused" (Emit.Binding.read "time.json" none) ["time", "Python's own library"]
  -- A call inside a branch is made only where Lean makes it.
  check "a call in a branch stays in the branch"
    (((do moduleOf (← loaded (flowOf [fnNode "a" "{ t: Text }" "| Done { t: Text }" "Done({ t: if size(in.t) == 0 then \"\" else regex.replace(\"a\", in.t, \"b\") })"])) "f").map
      (fun (py : String) => has py "    else:\n        answer = provided.regex_replace(\"a\", input.t, \"b\")\n")).toOption == some true)

/-- A golden package is exactly what `flow emit` gives. -/
def golden (name : String) (files : List Emit.File) : IO Unit := do
  let dir : System.FilePath := "examples/emitted" / name
  if !(← dir.pathExists) then
    check s!"the golden package examples/emitted/{name} is there" false
    return
  let mut differs : Option String := none
  for f in files do
    let path := dir / f.path
    if differs.isNone then
      if !(← path.pathExists) then differs := some f.path
      else if (← IO.FS.readFile path) != f.content then differs := some f.path
  expectEq s!"{name}: the golden package is what flow emit gives. Run tools/emit_golden.sh after a change to the generator" differs none
  expectEq s!"{name}: and holds no other file" (← filesUnder dir) (files.map (·.path))

/-- A language is in two places, and they agree. -/
def runLanguages : IO Unit := do
  expectEq "every language with a standard profile has an emitter, and no other has"
    (Emit.emitters.map (·.language)) ((Emit.vocabularies.filter (·.standard.isSome)).map (·.language))
  expectEq "each vocabulary has its language's row, and each language one vocabulary"
    (Emit.vocabularies.map (fun v => (v.rows.filter (·.slot == "language")).map (·.term))) (Emit.vocabularies.map (fun v => [v.language]))
  check "no two vocabularies share a group or a row"
    ((Emit.vocabularies.map (·.group)).eraseDups.length == Emit.vocabularies.length && (Emit.rows.map (·.term)).eraseDups.length == Emit.rows.length)
  check "every row of a vocabulary is of its group"
    (Emit.vocabularies.all (fun v => v.rows.all (fun r => r.term.startsWith (v.group ++ ":"))))
  -- What every language's tests read is built once, by no language
  let _ : Bool → Flow.Provided → Lean.Json := Emit.providedFixtures
  expectEq "the local times Lean knows something of are every language's" (Emit.zoneCases.map (·.1)) ["comes-twice", "comes-never", "in-utc"]
  check "and so is the stamp of a generated JSON file"
    (((Emit.jsonFile "abc" (Lean.Json.mkObj [])).splitOn "\"graph\": \"abc\"").length == 2)

end Tests.Emit
