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
  let nm ← Emit.Named.build (← loaded src)
  pure (nm.classes.map (fun c => String.ofList (((c.getD 1 "").toList.drop 6).dropLast)) ++ nm.aliases)

def has (text part : String) : Bool := (text.splitOn part).length > 1

def runNames : IO Unit := do
  let echo ← flowsOf "examples/fading-echo.json"
  let nm := (Emit.Named.build echo).toOption.getD {}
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
    ((Emit.Named.build <$> loaded (flowWith "type T = | None | Go { from: Int }" (handoff "a" "T"))).toOption.bind
      (·.toOption) |>.map (fun nm => (has nm.typesModule "class None_:\n    pass", has nm.typesModule "    from_: int",
        nm.aliases)))
    (some (true, true, ["T = None_ | Go"]))
  expectEq "two types that want one name"
    (classNames (flowWith "type AInput = { z: Int }" (handoff "a" "{ x: { y: Int } }"))).toOption
    (some ["AInput", "AInput2X", "AInput2"])
  expectError "an optional of Json is refused"
    (classNames (flowWith "" (handoff "a" "{ x: Json? }"))) ["can't yet emit", "optional"]
  expectError "a scalar type is refused by name"
    (classNames (flowWith "" (handoff "a" "{ x: Decimal }"))) ["can't yet emit", "Decimal"]
  expectError "two nodes with one Python name are refused"
    (classNames (flowWith "" (handoff "a-b" "Int" ++ "," ++ handoff "a_b" "Int"))) ["a-b", "a_b"]
  expectEq "a Python literal holds the text exactly" (Emit.pyString "a\"b\\c\né☃😀")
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
  let ((lines, _), _) ← (do Emit.nameAll flows; Emit.nodeFunction f n : Emit.M _).run {}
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
  expectError "an operation with no Python yet is refused by name"
    (pyOf "{ t: Text }" "| Done { t: Text }" "Done({ t: trim(in.t) })") ["can't yet emit", "the operation trim"]
  expectError "match is refused" (pyOf "{ t: Text? }" "| Done { t: Text }" "Done({ t: match in.t { none n => \"\" some s => s } })")
    ["can't yet emit", "match"]
  expectError "a provided call is refused"
    (pyOf "{ t: Text }" "| Done { b: Bool }" "Done({ b: regex.matches(\"a\", in.t) })") ["can't yet emit", "regex.matches"]
  expectError "a scalar literal is refused"
    (pyOf "{ }" "| Done { b: Bool }" "Done({ b: Date \"2026-12-23\" == Date \"2026-12-23\" })") ["can't yet emit", "Date"]

end Tests.Emit
