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

end Tests.Emit
