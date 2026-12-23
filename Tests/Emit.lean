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

end Tests.Emit
