import Tests.Harness
import Tests.Prove
import Flow
import Prove
open Tests Flow

namespace Tests.Provided

def bytesTy : Ty := .scalar .bytes
def sha (args : List Expr) : Expr :=
  .provided "hash.sha256" (.cons "data" bytesTy .nil) bytesTy (args.foldr .cons .nil)
def even (args : List Expr) : Expr :=
  .provided "my.even" (.cons "n" .int .nil) .bool (args.foldr .cons .nil)
def someBytes : Expr := .scalar .bytes (.bytes [1, 2])

/-- A world that answers `my.even` and `hash.sha256`, the hash with its argument turned round. -/
def world : World := fun name _ _ args =>
  match name, args with
  | "my.even", [.int n] => some (.bool (n % 2 == 0))
  | "hash.sha256", [.bytes bs] => some (.bytes bs.reverse)
  | _, _ => none

def ints (ns : List Int) : Expr := .listLit ((ns.map (fun n => Expr.lit (.int n))).foldr .cons .nil)

def run : IO Unit := do
  -- Its type
  expectEq "a provided call has its result type" (typeOf [] none (sha [someBytes])).toOption (some bytesTy)
  expectEq "and the type that is expected, when it is that" (typeOf [] (some bytesTy) (sha [someBytes])).toOption
    (some bytesTy)
  expectError "another type expected is a fault" (typeOf [] (some .int) (sha [someBytes])) ["expected Int", "Bytes"]
  expectError "an argument too few is a fault that names the interface and what it takes" (typeOf [] none (sha []))
    ["hash.sha256", "data: Bytes", "1 argument", "0"]
  expectError "an argument too many is a fault" (typeOf [] none (sha [someBytes, someBytes]))
    ["hash.sha256", "data: Bytes", "1 argument", "2"]
  expectError "an argument of the wrong type is a fault that names the interface" (typeOf [] none (sha [.lit (.int 1)]))
    ["hash.sha256", "data: Bytes", "expected Bytes", "Int"]
  expectEq "an argument is typed with the parameter's type expected, so [] will do"
    (typeOf [] none (.provided "my.sum" (.cons "ns" (.list .int) .nil) .int (.cons (.listLit .nil) .nil))).toOption
    (some .int)
  expectError "a result type with no values is a fault"
    (typeOf [] none (.provided "my.never" .nil (.union .nil) .nil)) ["my.never", "no value"]
  let evens : Expr := .listOp .filter (ints [1, 2, 3, 4]) "x" (even [.var "x"])
  expectEq "a call types inside filter" (typeOf [] none evens).toOption (some (.list .int))
  let count : Expr := .fold (ints [1, 2, 4]) (.lit (.int 0)) "acc" "x"
    (.ite (even [.var "x"]) (.bin .add (.var "acc") (.lit (.int 1))) (.var "acc"))
  expectEq "and inside fold" (typeOf [] none count).toOption (some .int)

  -- Its meaning
  expectEq "a call is what the world answers" (eval world [] (sha [someBytes])) (some (.bytes [2, 1]))
  expectEq "the world that answers nothing leaves it stuck" (eval World.none [] (sha [someBytes])) none
  expectEq "filter asks the world for each element" (eval world [] evens)
    (some (Value.listOf [.int 2, .int 4]))
  expectEq "fold asks the world for each element" (eval world [] count) (some (.int 2))
  expectEq "a stuck argument leaves the call stuck" (eval world [] (sha [.var "nothing"])) none

  -- Which types have a value
  let scalars := Scalar.all.all (fun s => (Ty.scalar s).inhabited)
  check "every scalar type has a value" scalars
  check "Bool, Int, Text and Json have a value" ([Ty.bool, .int, .text, .opaque].all (·.inhabited))
  check "a list, an optional, a map and a set have a value, whatever they hold"
    ([Ty.list (.union .nil), Ty.opt (.union .nil), .map .int (.union .nil), .set (.union .nil)].all (·.inhabited))
  check "a union with no cases has none" (!(Ty.union .nil).inhabited)
  check "a record has one when each field has" (Ty.recordOf [("a", .int), ("b", .text)]).inhabited
  check "a record with a field that has none has none" (!(Ty.recordOf [("a", .int), ("b", .union .nil)]).inhabited)
  check "a union has one when some case has" (Ty.cases [("A", .union .nil), ("B", .int)]).inhabited
  check "a union whose every case has none has none" (!(Ty.cases [("A", .union .nil)]).inhabited)

/-- What reading declarations gives, as text to compare: each interface with its signature, and `exact` or not. -/
def shown (ps : List Flow.Provided) : List String :=
  ps.map (fun d => (if d.exact then "exact " else "") ++ d.name ++ "(" ++ d.params.showFields ++ "): " ++ d.res.show ++
    (if d.ensuresText == "" then "" else " ensures " ++ d.ensuresText))

def own : String :=
"type P = { x: Int }
provided my.pick(p: P, alt: Int?): { got: Int }?
provided exact my.twice(n: Int): Int
  ensures out == n + n
provided my.now(): Text"

def labelFlow : String :=
"{\"flows\": [{\"name\": \"label\", \"start\": \"hash\",
  \"types\": \"provided my.twice(n: Int): Int ensures out == n + n\",
  \"nodes\": [{\"name\": \"hash\", \"kind\": \"function\", \"in\": \"{ data: Bytes, n: Int }\",
    \"out\": \"| Done { key: Bytes, m: Int }\", \"ends\": [\"Done\"],
    \"transform\": \"Done { key: hash.sha256(in.data), m: my.twice(in.n) }\"}],
  \"edges\": []}]}"

def runParse : IO Unit := do
  -- The standard set
  let std := standardProvided
  expectEq "the standard set is 17 interfaces" std.length 17
  expectEq "each with its signature, and exact where every language gives the same bytes" (shown std)
    ["regex.matches(pattern: Text, text: Text): Bool",
     "regex.replace(pattern: Text, text: Text, replacement: Text): Text",
     "exact float.add(a: Float64, b: Float64): Float64",
     "exact float.sub(a: Float64, b: Float64): Float64",
     "exact float.mul(a: Float64, b: Float64): Float64",
     "exact float.div(a: Float64, b: Float64): Float64",
     "exact float.sqrt(x: Float64): Float64",
     "exact float.of_decimal(d: Decimal): Float64",
     "exact float.to_decimal(x: Float64, scale: Int, mode: " ++ Ty.rounding.show ++ "): (Decimal)?",
     "exact hash.sha256(data: Bytes): Bytes ensures size(out) == 32",
     "zone.to_local(at: Instant, zone: Text): ({date: Date, time: Time})?",
     "zone.to_instant(date: Date, time: Time, zone: Text): (Instant)?",
     "locale.upper(text: Text, locale: Text): Text",
     "locale.lower(text: Text, locale: Text): Text",
     "locale.compare(a: Text, b: Text, locale: Text): Int",
     "compress.deflate(data: Bytes): Bytes",
     "exact compress.inflate(data: Bytes): (Bytes)?"]
  check "a contract is kept as an expression too" ((std.find? (·.name == "hash.sha256")).any (·.ensures.isSome))

  -- A comment inside a contract (the review's first finding): the contract is the one written, and so is its text.
  let contractOf := fun (src : String) => ((parseDecls src).toOption.bind (·.2.head?)).map (fun d => (d.ensures, d.ensuresText))
  let written := contractOf "provided x.f(a: Int): Int ensures out == a or out == 0"
  check "a contract on one line is read" ((written.bind (·.1)).isSome)
  expectEq "a comment inside a contract doesn't cut the contract short"
    (contractOf "provided x.f(a: Int): Int\n  ensures out == a   -- the usual answer\n    or out == 0") written
  expectEq "false, a comment, then more: the contract isn't false"
    ((contractOf "provided x.f(a: Int): Int\n  ensures false -- note\n    or out == a").map (·.2)) (some "false or out == a")
  expectEq "two dashes inside a text aren't a comment, in the contract or in its text"
    ((contractOf "provided x.f(a: Text): Int\n  ensures size(\"--\") == 2 -- note\n    and out == size(a)").map (·.2))
    (some "size(\"--\") == 2 and out == size(a)")
  check "and that contract is the whole of it"
    ((contractOf "provided x.f(a: Text): Int\n  ensures size(\"--\") == 2 -- note\n    and out == size(a)").map (·.1)
      == (contractOf "provided x.f(a: Text): Int ensures size(\"--\") == 2 and out == size(a)").map (·.1))

  let readme ← IO.FS.readFile "docs/language.md"
  for d in std do
    check s!"the language page's table has {d.name}" ((readme.splitOn s!"`{d.name}(").length > 1)

  -- A flow's own
  let decls := parseDecls own std
  expectEq "a flow's own declarations follow the standard set" ((decls.toOption.map (·.2)).map (fun ps => shown (ps.drop 17)))
    (some ["my.pick(p: {x: Int}, alt: (Int)?): ({got: Int})?", "exact my.twice(n: Int): Int ensures out == n + n",
      "my.now(): Text"])
  expectEq "and its types are read as before" (decls.toOption.map (·.1.map (·.1))) (some ["P"])
  expectEq "parseTypes still gives the types alone" ((parseTypes own).toOption.map (·.map (·.1))) (some ["P"])
  let all := (decls.toOption.map (·.2)).getD []
  let tyOf := fun (src : String) => (parseExpr src all).bind (typeOf [("in", .recordOf [("n", .int), ("d", .scalar .bytes)])] none)
  expectEq "a call of its own interface types" (tyOf "my.pick({ x: in.n }, none)").toOption
    (some (Ty.opt (.recordOf [("got", .int)])))
  expectEq "a call with no arguments" (tyOf "my.now()").toOption (some .text)
  expectEq "a call of a standard interface" (tyOf "regex.matches(\"a+\", \"aa\")").toOption (some .bool)
  expectEq "a call inside an operation and an operator" (tyOf "size(to_hex(hash.sha256(in.d))) + my.twice(1)").toOption
    (some .int)
  expectEq "a call as an operand" (tyOf "my.twice(in.n) + my.twice(1)").toOption (some .int)
  expectEq "a call in a filter" (tyOf "filter([1, 2], x => regex.matches(\"1\", to_text(x)))").toOption (some (.list .int))

  -- Faults
  expectError "a call of an interface nothing declares names the nearest" (parseExpr "1 + hash.sha265(in.n)" all)
    ["line 1, column 5", "hash.sha265", "hash.sha256"]
  expectError "without declarations, any such call is a fault" (parseExpr "my.twice(1)") ["line 1, column 1", "my.twice"]
  expectError "an interface declared twice" (parseDecls "provided a.b(): Int\nprovided a.b(x: Int): Int" std)
    ["line 2, column 10", "a.b", "twice"]
  expectError "a standard interface declared again" (parseDecls "provided hash.sha256(data: Bytes): Bytes" std)
    ["line 1, column 10", "hash.sha256", "standard"]
  expectError "a parameter named twice" (parseDecls "provided a.b(x: Int, x: Text): Int" std)
    ["line 1, column 10", "a.b", "x", "twice"]
  expectError "a parameter named out" (parseDecls "provided a.b(out: Int): Int" std) ["line 1, column 10", "a.b", "out"]
  expectError "a contract that isn't a Bool" (parseDecls "provided a.b(x: Int): Int ensures out + x" std)
    ["a.b", "ensures", "Bool"]
  expectError "a contract that calls a provided interface"
    (parseDecls "provided a.b(x: Int): Int ensures out == size(hash.sha256(from_hex(\"00\")))" std)
    ["line 1, column 47", "contract", "provided"]
  expectError "a contract that names what isn't a parameter or out" (parseDecls "provided a.b(x: Int): Int ensures out == y" std)
    ["a.b", "ensures", "y"]
  expectError "a type the flow doesn't have" (parseDecls "provided a.b(x: Nope): Int" std) ["line 1, column 17", "Nope"]
  expectError "a declaration without a group" (parseDecls "provided b(x: Int): Int" std) ["line 1, column 11", "."]
  expectError "language comes first, before a declaration" (parseDecls "provided a.b(): Int\nlanguage 1.0" std)
    ["line 2, column 1"]
  expectEq "and a declaration after it is read" ((parseDecls "language 1.0\nprovided a.b(): Int" std).toOption.map (·.2.length))
    (some 18)

  -- What was written before still means what it did
  expectEq "a field of a name is still a field" (parseExpr "in.words" all).toOption (some (.field (.var "in") "words"))
  expectEq "fields in arithmetic" (parseExpr "p.first * p.second" all).toOption
    (some (.bin .mul (.field (.var "p") "first") (.field (.var "p") "second")))
  expectEq "a field of a call's result" ((parseExpr "my.pick(in, none)" all).toOption.map (fun _ => true)) (some true)

  -- In a stored flow
  match (Lean.Json.parse labelFlow).bind loadFlows with
  | .error e => check s!"a flow that declares and calls loads: {e}" false
  | .ok flows =>
    expectEq "a flow that declares and calls an interface has no fault" (flows.flatMap (fun f => (faultsOf flows f).map (·.message))) []
    expectEq "and it has the standard set and its own" (flows.map (·.provided.length)) [18]

open Tests.Review (flowsOf) in
open Tests.Check (has) in
open Tests.Prove (bys expectRefused isProved) in
/-- Obligations that call a provided interface: what the search does, what is assumed, and what a proof may use. -/
unsafe def runProve : IO Unit := do
  let env ← Prove.loadEnv
  let flows ← flowsOf "Tests/data/provided.json"
  expectEq "the flows that call provided interfaces load" (flows.map (·.name))
    ["hashed", "hashed-31", "own", "absurd", "uncalled", "asked", "guarded"]
  let checks := flows.map (fun f => checkFlow flows f 3 10000)
  expectEq "none has a fault" (checks.flatMap (·.faults.map (·.message))) []
  let ofFlow := fun (name : String) => (checks.find? (·.flow == name)).getD { flow := "", status := "", faults := [], obligations := [], unreached := [] }
  -- The search
  expectEq "the search leaves an obligation that calls a provided interface open, and one that doesn't as it was"
    (checks.map (fun c => (c.flow, bys c)))
    [("hashed", [("ensures:hash", "open")]), ("hashed-31", [("ensures:hash", "open")]), ("own", [("ensures:hash", "open")]),
     ("absurd", [("ensures:next", "open")]), ("uncalled", [("ensures:next", "open")]), ("asked", []),
     ("guarded", [("guards:look:Seen", "open")])]
  check "and says that no value was tried" (has (ofFlow "hashed").toText "calls a provided interface, so no value was tried")
  check "a guard that calls one isn't reported as never taken" ((checks.flatMap (·.deadEdges)).isEmpty)
  check "an obligation that calls none doesn't say so" (!has (ofFlow "uncalled").toText "provided interface")
  -- What is assumed
  expectEq "each contract a flow's calls rest on is listed" (checks.map (fun c => (c.flow, c.assumed)))
    [("hashed", [("hash.sha256", "size(out) == 32")]), ("hashed-31", [("hash.sha256", "size(out) == 32")]), ("own", []),
     ("absurd", [("my.never", "false")]), ("uncalled", []), ("asked", []), ("guarded", [])]
  check "as a line of kind assumed" (has (ofFlow "hashed").toText "  assumed  hash.sha256: size(out) == 32")
  check "and in JSON" (has (ofFlow "hashed").toJson.compress "\"assumed\":[{\"ensures\":\"size(out) == 32\",\"interface\":\"hash.sha256\"}]")
  check "each obligation says what its proof may assume, which is what the stored check keeps"
    (has (ofFlow "hashed").toJson.compress "\"assumes\":[{\"ensures\":\"size(out) == 32\",\"interface\":\"hash.sha256\"}]")
  check "a flow that assumes nothing has no such field" (!has (ofFlow "uncalled").toJson.compress "assumed")
  -- Examples
  expectEq "an example isn't checked against an ensures that calls a provided interface" (checks.map (fun c => (c.flow, c.unchecked.length)))
    [("hashed", 0), ("hashed-31", 0), ("own", 0), ("absurd", 0), ("uncalled", 0), ("asked", 1), ("guarded", 0)]
  check "and flow check says so" (has (ofFlow "asked").toText "  unchecked ask: ")
  -- Settling
  let (settled, _) ← Prove.settle env flows checks []
  expectEq "flow_auto proves none of these: each needs a step by hand, or can't be proved" (settled.map (fun c => (c.flow, c.status, bys c)))
    [("hashed", "open", [("ensures:hash", "open")]), ("hashed-31", "open", [("ensures:hash", "open")]),
     ("own", "open", [("ensures:hash", "open")]), ("absurd", "open", [("ensures:next", "open")]),
     ("uncalled", "open", [("ensures:next", "open")]), ("asked", "sound", []),
     ("guarded", "open", [("guards:look:Seen", "open")])]
  check "the statement names the world and what it is assumed to keep"
    ((settled.flatMap (·.obligations)).all (fun o => has o.lean "World" && has o.lean "Fits" && has o.lean "HasType"))
  check "and the contract, where there is one" (((ofFlow "hashed").obligations.map (·.assumes.length)) == [1])

  -- Stored proofs
  let stored ← Tests.Prove.storedIn "Tests/data/provided.proofs.json"
  let (proved, _) ← Prove.settle env flows checks stored
  expectEq "a proof may use a contract, and what a fitting world answers" (proved.map (fun c => (c.flow, c.status, bys c)))
    [("hashed", "sound", [("ensures:hash", "key-is-32-bytes")]), ("hashed-31", "open", [("ensures:hash", "open")]),
     ("own", "open", [("ensures:hash", "open")]), ("absurd", "sound", [("ensures:next", "from-a-contract-nothing-meets")]),
     ("uncalled", "open", [("ensures:next", "open")]), ("asked", "sound", []),
     ("guarded", "sound", [("guards:look:Seen", "one-guard-accepts")])]
  let attempts := fun (name : String) => ((proved.find? (·.flow == name)).map (fun c => c.obligations.flatMap (·.attempts))).getD []
  check "the same proof doesn't prove that the hash is 31 bytes" ((attempts "hashed-31").any (fun a => has a.2 "32"))
  check "nor anything of an interface with no contract" ((attempts "own").map (·.1) == ["needs-a-contract"])
  check "a flow proved from a contract nothing can meet says what it assumed"
    (has ((proved.find? (·.flow == "absurd")).map (·.toText)).get! "flow absurd: sound" &&
     has ((proved.find? (·.flow == "absurd")).map (·.toText)).get! "  assumed  my.never: false")
  -- What a proof can't do
  match (ofFlow "hashed").obligations, (ofFlow "own").obligations with
  | [h], [o] =>
    let start := "flow_intro\nrename_i wd hfit hm o d hd ho heval\n"
    expectRefused "a proof can't say which world it is"
      (← Prove.prove env h.goal (start ++ "have : wd = World.none := rfl\nsimp_all") {} h.assumes) []
    expectRefused "a proof can't assume what the interface answers"
      (← Prove.prove env h.goal (start ++ "have : wd \"hash.sha256\" (.cons \"data\" (.scalar .bytes) .nil) (.scalar .bytes) [d] = some (.bytes []) := by assumption\nsimp_all") {} h.assumes) []
    expectRefused "a proof can't take more hypotheses than the statement has"
      (← Prove.prove env h.goal "intro wd hfit hm i o hi hgives hmore\nexact absurd hmore (by simp)" {} h.assumes) []
    expectRefused "a proof can't use a contract the flow doesn't declare"
      (← Prove.prove env o.goal "flow_intro\nrename_i wd hfit o d hd ho heval\nhave hm : wd.Meets { name := \"my.id\", params := .cons \"data\" (.scalar .bytes) .nil, res := .scalar .bytes, ens := .lit (.bool false) } := by assumption\nsimp_all" {} o.assumes) []
    expectRefused "without the contract passed, the proof that needs it fails"
      (← Prove.prove env h.goal ((stored.find? (·.name == "key-is-32-bytes")).map (·.lean)).get!) []
  | _, _ => check "hashed and own have one obligation each" false

  -- The example: a file's label. Its key is the hash in hex, so 64 characters, which only the hash's contract shows.
  let label ← flowsOf "examples/label.json"
  let labelChecks := label.map (fun f => checkFlow label f 3 10000)
  expectEq "the label: no faults" (labelChecks.flatMap (·.faults.map (·.message))) []
  let (alone, _) ← Prove.settle env label labelChecks []
  expectEq "the label: open without its proof" (alone.map (fun c => (c.flow, c.status, bys c)))
    [("label-file", "open", [("ensures:label", "open")])]
  let (labelled, _) ← Prove.settle env label labelChecks (← Tests.Prove.storedIn "examples/label.proofs.json")
  expectEq "the label: sound with its proof" (labelled.map (fun c => (c.flow, c.status, bys c)))
    [("label-file", "sound", [("ensures:label", "key-is-64-characters")])]
  expectEq "the label: it says which contract that rests on" (labelled.map (·.assumed))
    [[("hash.sha256", "size(out) == 32")]]
  let labelIn ← Tests.Review.json "examples/label-in.json"
  expectEq "the label: with the answers, the key is the hash of abc in hex, and a .png is an image"
    (Tests.Review.restOf (runRequest label "label-file" labelIn (some (← Tests.Review.json "examples/label-answers.json"))))
    "{\"case\":\"Labelled\",\"ended\":\"label\",\"value\":{\"image\":true,\"key\":\"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad\"}}"
  expectEq "the label: without them, the run names the hash and its argument"
    (Tests.Review.restOf (runRequest label "label-file" labelIn none))
    "{\"in\":{\"data\":\"YWJj\"},\"node\":\"label\",\"unanswered\":\"hash.sha256\"}"

end Tests.Provided
