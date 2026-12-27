import Tests.Binding
open Tests Flow
open Lean (Json)
open Tests.Binding (binding profile read)

/-! What a node's body must do, as data: read from the binding, and held to the node. -/
namespace Tests.Examples

def case_ (name : String) (input out : Json) (more : List (String × Json) := []) : Json :=
  Json.mkObj ([("name", .str name), ("in", input), ("out", out)] ++ more)
def idOf (s : String) : Json := Json.mkObj [("id", .str s)]
def judged (v : String) : Json := Json.mkObj [("tag", .str "Judged"), ("value", Json.mkObj [("verdict", Json.mkObj [("tag", .str v)])])]
def examples (cases : List Json) (more : List (String × Json) := []) (flow := "check-item") (node := "check-claim") : Json :=
  Json.mkObj ([("name", .str "claim-examples"), ("flow", .str flow), ("node", .str node), ("cases", .arr cases.toArray)] ++ more)

/-- The corpus check, bound with the examples given for each node. -/
def corpus (judgedBy : List (String × Json)) : IO (Except String (Emit.Binding × List Emit.File)) := do
  let flows ← Tests.Review.flowsOf "examples/corpus-check.json"
  let file ← Tests.Emit.readFile "examples/corpus-check.json"
  pure (do
    let b ← read (binding [("binding", .str "corpus-python"), ("flow", .str "corpus-check"), ("package", .str "corpus_check"), ("exports", .null),
      ("bodies", .null), ("judgedBy", Json.mkObj judgedBy)] (profile [("provides", .null)]))
    pure (b, ← Emit.package file flows "corpus-check" b "open"))

def good : List Json := [case_ "passed" (idOf "claim-1") (judged "Passed"), case_ "nothing" (idOf "") .null [("shown", .bool true)]]

def at_ (cases : List Json) (more : List (String × Json) := []) : IO (Except String (Emit.Binding × List Emit.File)) :=
  corpus [("check-item/check-claim", examples cases more)]

def run : IO Unit := do
  -- Read
  let ok ← at_ good [("survivors", .num 2)]
  check "a binding names the examples of a node's body" ok.isOk
  let b := (ok.toOption.map (·.1)).getD { package := "x" }
  expectEq "they are read as they are written: the names, what is shown, and the survivors allowed"
    (b.examples.map (fun (k, e) => (k, e.name, e.flow, e.node, e.examples.map (fun x => (x.name, x.shown)), e.survivors)))
    [("check-item/check-claim", "claim-examples", "check-item", "check-claim", [("passed", false), ("nothing", true)], some 2)]
  let other := ((← at_ [case_ "passed" (idOf "claim-1") (judged "Failed"), case_ "nothing" (idOf "") .null [("shown", .bool true)]] [("survivors", .num 2)]).toOption.map (·.1.digest)).getD ""
  check "a changed example changes the binding's digest" (other != "" && other != b.digest)
  let none_ := ((← corpus []).toOption.map (·.1.digest)).getD ""
  let bare := (((read (binding [("binding", .str "corpus-python"), ("flow", .str "corpus-check"), ("package", .str "corpus_check"), ("exports", .null),
      ("bodies", .null)] (profile [("provides", .null)]))).toOption).map (·.digest)).getD "x"
  expectEq "a binding with no examples has the digest it had" none_ bare
  -- Refused, each with a sentence that names the example
  expectError "an input that isn't of the node's type" ((← at_ [case_ "wrong-in" (Json.mkObj [("id", .num 1)]) .null]).map (·.2.length))
    ["claim-examples", "wrong-in", "in", "check-claim"]
  expectError "an output that isn't of the node's type" ((← at_ [case_ "wrong-out" (idOf "a") (judged "Maybe")]).map (·.2.length))
    ["claim-examples", "wrong-out", "out"]
  expectError "two outputs for one input" ((← at_ [case_ "one" (idOf "a") (judged "Passed"), case_ "other" (idOf "a") (judged "Failed")]).map (·.2.length))
    ["one", "other", "same input"]
  expectError "a name given twice" ((← at_ [case_ "one" (idOf "a") .null, case_ "one" (idOf "b") .null]).map (·.2.length)) ["one", "twice"]
  expectError "no example at all" ((← at_ []).map (·.2.length)) ["claim-examples", "no example"]
  expectError "a node that isn't there" ((← corpus [("check-item/no-such", examples good)]).map (·.2.length)) ["no-such", "check-claim"]
  expectError "a node that has no body" ((← corpus [("check-item/route-item", examples good [] "check-item" "route-item")]).map (·.2.length))
    ["route-item", "function", "no body"]
  expectError "examples for another node than the one they are named at"
    ((← corpus [("check-item/check-unit", examples good)]).map (·.2.length)) ["check-unit", "check-claim", "claim-examples"]
  expectError "a node named twice" ((← corpus [("check-item/check-claim", examples good), ("Check-Item/Check-Claim", examples good)]).map (·.2.length)) ["twice"]
  expectError "an unknown field of an example" ((← at_ [case_ "one" (idOf "a") .null [("code", .str "return 1")]]).map (·.2.length)) ["unknown field code"]
  expectError "survivors that isn't a count" ((← at_ good [("survivors", .num (-1))]).map (·.2.length)) ["survivors"]
  -- A field the type doesn't have is a slip of the pen, and an optional one misspelt would ask for its absence
  expectError "an input with a field its type hasn't" ((← at_ [case_ "extra-in" (Json.mkObj [("id", .str "a"), ("idd", .str "b")]) .null]).map (·.2.length))
    ["claim-examples", "extra-in", "in", "idd"]
  expectError "an output with one, however deep" ((← at_ [case_ "extra-out" (idOf "a") (Json.mkObj [("tag", .str "Judged"),
    ("value", Json.mkObj [("verdict", Json.mkObj [("tag", .str "Passed")]), ("noet", .str "x")])])]).map (·.2.length)) ["extra-out", "out", "value.noet"]
  expectError "a case with more than its tag and value" ((← at_ [case_ "extra-case" (idOf "a") (Json.mkObj [("tag", .str "Judged"),
    ("value", Json.mkObj [("verdict", Json.mkObj [("tag", .str "Passed"), ("value", .str "why")])])])]).map (·.2.length)) ["extra-case", "value.verdict.value"]
  let opt : Ty := .union (.cons "none" (.record .nil) (.cons "some" (.record (.cons "a" .int .nil)) .nil))
  let deep : Ty := .record (.cons "xs" (.list opt) (.cons "m" (.map .text opt) (.cons "j" .opaque .nil)))
  let j := fun (s : String) => (Json.parse s).toOption.getD .null
  expectEq "fields are looked for in lists, maps and optionals, and never in a Json"
    (Emit.unknownFields deep (j "{\"xs\":[null,{\"a\":1,\"b\":2}],\"m\":{\"k\":{\"c\":1}},\"j\":{\"any\":1}}")) ["m.k.c", "xs.1.b"]
  -- An output that breaks the node's contract
  let flows ← Tests.Review.flowsOf "examples/emitted/shapes.json"
  let file ← Tests.Emit.readFile "examples/emitted/shapes.json"
  let picked := fun (m : Int) => Json.mkObj [("tag", .str "Picked"), ("value", Json.mkObj [("m", .num m)])]
  let shapes := fun (out : Json) => (do
    let b ← read (binding [("binding", .str "shapes-python"), ("flow", .str "choose"), ("package", .str "shapes"), ("exports", .null), ("bodies", .null),
      ("judgedBy", Json.mkObj [("pick", examples [case_ "three" (Json.mkObj [("n", .num 3)]) out] [] "choose" "pick")])] (profile [("provides", .null)]))
    Emit.package file flows "choose" b "open")
  check "an output that keeps the node's contract is taken" (shapes (picked 3)).isOk
  expectError "an output that breaks the node's contract" ((shapes (picked 4)).map (·.length)) ["three", "ensures"]

end Tests.Examples
