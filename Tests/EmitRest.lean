import Tests.Emit
open Tests Flow

/-! `flow emit` for the rest of the graph and the runtime: bounds, what the caller supplies, `each`, every type and
operation, and provided interfaces. -/
namespace Tests.EmitRest
open Tests.Review (flowsOf)
open Tests.Emit (loaded has moduleOf graph fnNode handoff edgeJson casesOf strOf valOf flowIn nodeIn readFile expectPy flowOf)
open Tests.Command (parse)

def looping : String :=
  graph [fnNode "a" "{ n: Int }" "| Done | Go { n: Int }" "if in.n == 0 then Done else Go(in)", handoff "h" "{ n: Int }"]
    [edgeJson "again" "a" "Go" "a" "out" [("bound", .num 3), ("otherwise", .str "h")]]

def runLoop : IO Unit := do
  expectEq "the generator's version" Emit.version "0.3.0"
  let flows := (loaded looping).toOption.getD []
  let text := (moduleOf flows "f").toOption.getD ""
  check "a flow with a bound keeps a state" (has text
    "@dataclass\nclass _State:\n    \"\"\"What one run of f carries from node to node.\"\"\"\n\n    budget: dict[str, int]\n")
  check "a bounded edge goes to otherwise when the bound is spent, and takes one when it isn't" (has text (
    "def _at_a(input: AInput, state: _State) -> Rest | Goto:\n" ++
    "    output = a(input)\n" ++
    "    if isinstance(output, Done):\n" ++
    "        return Ended(\"f\", \"a\", \"Done\", None)\n" ++
    "    edges = _edges_of_a(input, output)\n" ++
    "    if edges == [\"again\"]:\n" ++
    "        next_input = _bind_again(input, output)\n" ++
    "        if state.budget[\"again\"] == 0:\n" ++
    "            return HandedOff(\"f\", \"h\", next_input)\n" ++
    "        state.budget[\"again\"] -= 1\n" ++
    "        return Goto(_at_a, next_input)\n" ++
    "    return NoEdge(\"f\", \"a\", output, edges)\n"))
  check "run fills the budget anew, and follows each Goto" (has text (
    "    state = _State(budget={\"again\": 3})\n" ++
    "    step = _at_a(input, state)\n" ++
    "    while isinstance(step, Goto):\n" ++
    "        step = step.at(step.input, state)\n" ++
    "    return step\n"))
  let f := flowIn flows "f"
  let (runs, _, missing) := Emit.runFixtures flows f
  check "a run that spends the bound is a fixture" ((casesOf runs).any (fun c =>
    (valOf c "rest").compress == "{\"handedOff\":\"h\",\"input\":{\"n\":1}}"))
  expectEq "and nothing is missing" missing.length 0

def relationFlow : String :=
  graph ["{\"name\":\"a\",\"kind\":\"relation\",\"in\":\"{ n: Int }\",\"out\":\"| Picked { m: Int }\",\"ends\":[\"Picked\"],\"ensures\":\"out == Picked({ m: in.n })\"}"] []

def effectFlow (withNode : Bool) : String :=
  let effect := "{\"name\":\"ask\",\"kind\":\"effect\",\"in\":\"Int\",\"out\":\"| Done\",\"ends\":[\"Done\"]}"
  let fn := fnNode "a" "Int" "| Done | Go" "if in == 0 then Done else Go"
  if withNode then graph [fn, effect] [edgeJson "to-ask" "a" "Go" "ask" "in"]
  else graph [fnNode "a" "Int" "| Done" "Done"] []

def runSupplied : IO Unit := do
  let corpus ← flowsOf "examples/corpus-check.json"
  let item := (moduleOf corpus "check-item").toOption.getD ""
  check "a flow with effect nodes has Supplied, a function for each" (has item (
    "@dataclass(frozen=True)\nclass Supplied:\n" ++
    "    \"\"\"What the caller supplies to check-item: a function for each effect or relation node. One may return None,\n" ++
    "    for no answer.\"\"\"\n\n" ++
    "    check_claim: Callable[[ClaimValue], CheckClaimOutput | None]\n" ++
    "    check_unit: Callable[[ClaimValue], CheckClaimOutput | None]\n"))
  check "bodies fills one from the body files" (has item (
    "def bodies() -> Supplied:\n    \"\"\"What the body files under bodies/ supply.\"\"\"\n    return Supplied(\n" ++
    "        check_claim=_bodies.check_claim,\n        check_unit=_bodies.check_unit,\n    )\n"))
  check "a node that promises nothing has a check that holds" (has item
    "def _ensures_check_claim(input: ClaimValue, output: CheckClaimOutput) -> bool:\n    \"\"\"check-claim promises nothing of its output.\"\"\"\n    return True\n")
  check "an effect node asks what was supplied, rests where there is no answer, and stops at a broken contract" (has item (
    "def _at_check_claim(input: ClaimValue, state: _State) -> Rest | Goto:\n" ++
    "    output = state.supplied.check_claim(input)\n" ++
    "    if output is None:\n" ++
    "        return Unanswered(\"check-item\", \"check-claim\", input)\n" ++
    "    if not is_a(output, CheckClaimOutput) or not _ensures_check_claim(input, output):\n" ++
    "        raise ContractBroken(\"check-item\", \"check-claim\", input, output)\n"))
  check "run takes what is supplied, or the body files" (has item (
    "def run(input: Item, supplied: Supplied | None = None) -> Rest:\n"))
  check "and keeps it in the state" (has item "    state = _State(supplied=bodies() if supplied is None else supplied)\n")
  let rel := (do moduleOf (← loaded relationFlow) "f")
  check "a relation node's ensures is a check of the output" (has (rel.toOption.getD "") (
    "    \"\"\"Whether an output keeps what a promises: out == Picked({ m: in.n })\"\"\"\n" ++
    "    return output == Picked(PickedValue(m=input.n))\n"))
  -- Body files: made once, kept through an edit, kept when the node goes.
  let dir : System.FilePath := ".lake/emit-bodies-test"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  let pkg := fun (withNode : Bool) => (do
    Emit.package (Tests.Command.parse (effectFlow withNode)) (← loaded (effectFlow withNode)) "f" { package := "p" } "sound")
  let first := (pkg true).toOption.getD []
  let body := "src/p/bodies/f/ask.py"
  check "an effect node has a body file, marked once" ((first.find? (·.path == body)).map (·.once) == some true)
  check "the body says it isn't written" (((first.find? (·.path == body)).map (fun f => has f.content
    "def ask(input: int) -> Done | None:\n    \"\"\"The effect node ask of f. Return None when there is no answer.\"\"\"\n    raise NotImplementedError(\"ask of f has no body yet\")\n")).getD false)
  let (w, _, _, k) ← Emit.writeOut dir first
  check "a first write writes the body" (w == first.length && k == 0)
  IO.FS.writeFile (dir / body) "mine\n"
  let (w2, _, _, k2) ← Emit.writeOut dir first
  expectEq "a second leaves an edited body, and says so" (w2, k2) (0, 1)
  expectEq "the edit is there" (← IO.FS.readFile (dir / body)) "mine\n"
  let (_, _, _, k3) ← Emit.writeOut dir ((pkg false).toOption.getD [])
  expectEq "the body stays when its node leaves the flow" ((← IO.FS.readFile (dir / body)), k3) ("mine\n", 1)
  check "the generated file beside it goes" (!(← (dir / "src/p/bodies/f/__init__.py").pathExists))

/-- A fixture's answers, which are kept by flow, as `flow run --answers` reads them: by node. -/
def byNode (answers : Lean.Json) : Lean.Json :=
  match answers with
  | .obj flows => Lean.Json.mkObj (flows.toList.flatMap (fun (_, nodes) => match nodes with
      | .obj ns => ns.toList
      | _ => []))
  | other => other

def runAnswers : IO Unit := do
  let corpus ← flowsOf "examples/corpus-check.json"
  let item := flowIn corpus "check-item"
  let (runs, _, missing) := Emit.runFixtures corpus item
  expectEq "no run of check-item is missing" missing.length 0
  let again := (casesOf runs).map (fun c =>
    ((runRequest corpus "check-item" (valOf c "in") (some (byNode (valOf c "answers")))).toOption.bind (fun j => (j.getObjVal? "rest").toOption)) == some (valOf c "rest"))
  check "every run, given its own answers again, rests as its fixture says" (again.length > 6 && again.all id)
  let ends := (casesOf runs).map (fun c => (strOf (valOf c "rest") "ended", strOf (valOf c "rest") "case"))
  check "the runs reach each case of each effect node"
    ([("check-claim", "Judged"), ("check-claim", "Failed"), ("check-unit", "Judged"), ("check-unit", "Failed")].all ends.contains)
  check "and one rests unanswered, as flow run does with no answer"
    ((casesOf runs).any (fun c => strOf (valOf c "rest") "unanswered" == "check-claim"))
  let claim := Emit.suppliedFixtures item (nodeIn item "check-claim")
  check "a node that promises nothing has no case that breaks, and nothing missing"
    (claim.missing.isEmpty && (casesOf claim.json).all (fun c => valOf c "holds" == .bool true))
  check "its examples are cases" ((casesOf claim.json).any (fun c => strOf c "why" == "example"))
  let rel := (loaded relationFlow).toOption.getD []
  let a := Emit.suppliedFixtures (flowIn rel "f") (nodeIn (flowIn rel "f") "a")
  check "a relation node has outputs that keep its ensures and outputs that break it"
    ((casesOf a.json).any (fun c => valOf c "holds" == .bool true) && (casesOf a.json).any (fun c => valOf c "holds" == .bool false))
  let pkg := (Emit.package (← readFile "examples/corpus-check.json") corpus "check-item" { package := "corpus_check" } "sound").toOption.getD []
  check "a package with bodies has tests for them, and what a test supplies"
    (["tests/_given.py", "tests/test_bodies.py"].all (fun p => pkg.any (·.path == p)))
  check "a run's test supplies the fixture's answers" ((pkg.find? (·.path == "tests/test_check_item.py")).map (fun f => has f.content
    "rest = check_item.run(codec.INPUT_FROM_JSON[(\"check-item\", \"route-item\")](case[\"in\"]), _given.supplied(\"check-item\", case[\"answers\"]))") == some true)

def runEach : IO Unit := do
  let corpus ← flowsOf "examples/corpus-check.json"
  let text := (moduleOf corpus "corpus-check").toOption.getD ""
  check "an each edge runs its flow for each element, and fills a place for each" (has text (
    "    if edges == [\"split\"]:\n" ++
    "        results = []\n" ++
    "        for it in _each_split(input, output):\n" ++
    "            rest = _check_item.run(_bind_split(input, output, it), state.supplied.check_item)\n" ++
    "            match rest:\n" ++
    "                case Ended(case=\"Judged\", value=value):\n" ++
    "                    results.append(Judged(value))\n" ++
    "                case Ended(case=\"Failed\", value=value):\n" ++
    "                    results.append(Failed2(value))\n" ++
    "                case NoEdge() | UnansweredCall():\n" ++
    "                    return rest\n" ++
    "                case _:\n" ++
    "                    results.append(None)\n" ++
    "        return Goto(_at_check_completion, CheckCompletionInput(from_=output.value, results=results))\n"))
  check "the bind of an each edge takes the element" (has text
    "def _bind_split(input: CheckCorpusInput, output: CheckCorpusOutput, it: Item) -> Item:\n    return it\n")
  check "a gathering node may wait" (has text (
    "    if isinstance(output, Wait):\n        return Waiting(\"corpus-check\", \"check-completion\")\n"))
  check "none is asked for with is" (has text "any(r is None for r in input.results)")
  let top := flowIn corpus "corpus-check"
  let (runs, _, missing) := Emit.runFixtures corpus top
  expectEq "no run of the corpus check is missing" missing.length 0
  let rests := (casesOf runs).map (fun c => (valOf c "rest").compress)
  check "its runs reach the report, wait where a check gave no answer, and pass an empty list"
    (rests.any (has · "\"handedOff\":\"report\"") && rests.any (has · "\"waiting\":\"check-completion\"")
      && rests.any (has · "nothing was checked"))
  let again := (casesOf runs).map (fun c =>
    ((runRequest corpus "corpus-check" (valOf c "in") (some (byNode (valOf c "answers")))).toOption.bind (fun j => (j.getObjVal? "rest").toOption)) == some (valOf c "rest"))
  check "every run, given its own answers again, rests as its fixture says" (again.length > 10 && again.all id)
  let split := Emit.suppliedFixtures top (nodeIn top "check-corpus")
  check "an each edge has no next in a node's fixture, and isn't missing"
    (split.missing.isEmpty && (casesOf split.json).any (fun c => strOf c "edge" == "split" && valOf c "next" == .null))
  Tests.Emit.golden "corpus-check" ((Emit.package (← readFile "examples/corpus-check.json") corpus "corpus-check" { package := "corpus_check" } "sound").toOption.getD [])

/-- What the review of the graph half found. -/
def runMidReview : IO Unit := do
  let shapes ← flowsOf "examples/emitted/shapes.json"
  let top := (moduleOf shapes "ask-top").toOption.getD ""
  check "an effect node named like a flow the flow runs keeps its own field, and the flow its own"
    (has top "output = state.supplied.ask_inner(input)" && has top "rest = _ask_inner.run(input, state.supplied.ask_inner_2)")
  let askTop := flowIn shapes "ask-top"
  let (runs, _, _) := Emit.runFixtures shapes askTop
  let no := (casesOf runs).find? (fun c => strOf c "name" == "prefer-ask-No")
  check "answers are kept by flow, so two flows may each have a node of one name"
    ((no.map (fun c => (valOf (valOf c "answers") "ask-top").compress != "null")) == some true)
  let quoted := graph [fnNode "a" "{ xs: List Int }" "| Done | Go" "if length(in.xs) == 0 then Done else Go",
      "{\"name\":\"g\",\"kind\":\"function\",\"in\":\"{ from: { }, results: List (| Done)? }\",\"out\":\"| Done\",\"ends\":[\"Done\"],\"transform\":\"Done\",\"gathers\":\"e\\\"\\\"\\\"x\"}"]
    [edgeJson "e\"\"\"x" "a" "Go" "g" "{ xs: [] }" [("each", .str "in.xs"), ("via", .str "f")]]
  check "an edge's name can't end a docstring"
    (((do moduleOf (← loaded quoted) "f").map (fun t => has t "What e'''x runs f for")).toOption == some true)
  let item := (moduleOf (← flowsOf "examples/corpus-check.json") "check-item").toOption.getD ""
  check "a supplied output is held to the node's type all the way down"
    (has item "    if not is_a(output, CheckClaimOutput) or not _ensures_check_claim(input, output):\n")
  let down := flowIn shapes "countdown"
  let (druns, _, dmissing) := Emit.runFixtures shapes down
  check "a run that spends each bound is looked for"
    ((casesOf druns).any (fun c => strOf c "name" == "spends-again" && strOf (valOf c "rest") "handedOff" == "tired") && dmissing.isEmpty)
  let (sruns, _, _) := Emit.runFixtures shapes (flowIn shapes "spread")
  check "and one where a gathering node waits"
    ((casesOf sruns).any (fun c => strOf (valOf c "rest") "waiting" == "g"))
  check "a run with an answer that breaks ensures is a case, and says which node stops it"
    ((casesOf runs).any (fun c => strOf c "name" == "broken-ask-inner" && strOf (valOf c "broken") "node" == "ask-inner"))
  expectEq "only a body is made once"
    (["src/p/bodies/f/ask.py", "src/p/bodies/f/__init__.py", "src/bodies/f.py", "tests/fixtures/bodies/nodes/a.json", "src/bodies/bodies/f/ask.py"].map
      (fun p => (⟨p, ""⟩ : Emit.File).once))
    [true, false, false, false, true]
  let bodies := graph [fnNode "a" "Int" "| Done" "Done"] [] |>.replace "\"name\":\"f\"" "\"name\":\"bodies\""
  expectEq "a flow called bodies has a module of another name"
    ((loaded bodies).toOption.map (fun fs => fs.map Emit.flowModuleName)) (some ["bodies_flow"])

def runScalars : IO Unit := do
  let ops ← flowsOf "examples/emitted/ops.json"
  let text := (moduleOf ops "ops").toOption.getD ""
  check "a scalar literal is its type's of, on the text JSON holds"
    (has text "same=Decimal.of(\"1.0\") == Decimal.of(\"1.00\")" && has text "day=Date.of(\"2024-02-29\")")
  check "a sized literal is its number, and bytes are bytes"
    (has text "s=18446744073709551615" && has text "raw=b\"\\x00\\x01\\x02\\xff\"")
  check "a float literal is what JSON holds for it"
    (has text "nan=Float64.of(\"NaN\")" && has text "zero=Float64.of(\"-0.0\")" && has text "far=Float64.of(\"100000000000000000000000\")")
  check "operators on scalars are the classes' own"
    (has text "sum=input.a + input.b" && has text "times=(input.a + Duration.of(\"PT0.000000001S\")) * input.n"
      && has text "less=input.a < input.b")
  let files := (Emit.package (← readFile "examples/emitted/ops.json") ops "ops" { package := "ops" } "sound").toOption.getD []
  let fileOf := fun (p : String) => ((files.find? (·.path == p)).map (·.content)).getD ""
  check "a sized integer field is an int under its own name" (has (fileOf "src/ops/types.py") "    quantity: UInt16\n")
  let runtime := fileOf "src/ops/_runtime.py"
  check "the runtime holds each scalar class the package uses"
    (["class Decimal:", "class Float32(_Float):", "class Float64(_Float):", "class Date(_Whole):", "class Time(_Whole):",
      "class Instant(_Whole):", "class Duration(_Whole):", "UInt16 = typing.Annotated[int, Held("].all (has runtime))
  let echo ← flowsOf "examples/fading-echo.json"
  let echoFiles := (Emit.package (← readFile "examples/fading-echo.json") echo "echo-text" { package := "fading_echo" } "sound").toOption.getD []
  check "and none it doesn't"
    (echoFiles.any (fun f => f.path == "src/fading_echo/_runtime.py" && !has f.content "class Decimal" && !has f.content "class _Whole"))
  let manifest := (Lean.Json.parse (fileOf "flow-manifest.json")).toOption.getD .null
  expectEq "ops has nothing missing" (valOf manifest "missing").compress "[]"
  expectEq "and nothing cut" (valOf manifest "cut").compress "[]"
  check "a type a flow names as a scalar is named apart" (
    ((Tests.Emit.classNames (Tests.Emit.flowWith "type Date = { day: Int }" (fnNode "a" "Date" "| Done" "Done"))).map
      (fun (ns : List String) => ns.contains "Date2" && !ns.contains "Date")).toOption == some true)
  let scalars := (Lean.Json.parse (fileOf "tests/fixtures/scalars.json")).toOption.getD .null
  let verdict := fun (type : String) (json : Lean.Json) =>
    ((casesOf scalars).find? (fun c => strOf c "type" == type && valOf c "json" == json)).map (fun c => valOf c "refused")
  check "each scalar type's JSON is tried against Lean, what it refuses too"
    (verdict "Decimal" (.str "-0") == some (.bool true) && verdict "Decimal" (.str "1.50") == some (.bool false)
      && verdict "Time" (.str "24:00:00") == some (.bool true) && verdict "Bytes" (.str "AB==") == some (.bool true)
      && verdict "UInt8" (.num 256) == some (.bool true) && verdict "Uuid" (.str "123E4567-E89B-12D3-A456-426614174000") == some (.bool false))
  check "and a package's tests read them" (has (fileOf "tests/test_scalars.py") "with self.assertRaises(ValueError):")
  Tests.Emit.golden "ops" files

def matchRelation : String :=
  graph ["{\"name\":\"a\",\"kind\":\"relation\",\"in\":\"{ n: Int }\",\"out\":\"| Picked { m: Int } | Passed\",\"ends\":[\"Picked\",\"Passed\"],\"ensures\":\"match out { Picked p => p.m == in.n Passed => in.n == 0 }\"}"] []

def runCollections : IO Unit := do
  let ops ← flowsOf "examples/emitted/ops.json"
  let text := (moduleOf ops "ops").toOption.getD ""
  check "a match on a union is a Python match that binds each arm's name" (has text (
    "    match input.c:\n" ++
    "        case Red():\n" ++
    "            matched = 0\n" ++
    "        case Green(value=g):\n" ++
    "            matched = g.n\n" ++
    "        case Blue(value=b):\n" ++
    "            matched = len(b.t)\n"))
  check "a match on an optional asks whether it is None" (has text (
    "    if input.o is None:\n" ++
    "        matched_2 = 0 - 1\n" ++
    "    else:\n" ++
    "        v = input.o\n" ++
    "        matched_2 = v + 1\n"))
  check "sort_by is sorted with a key" (has text "sorted(input.people, key=lambda p: p.age)")
  check "and a loop for the keys when a key needs a statement" (has text (
    "    keys = []\n" ++
    "    for p_7 in input.people:\n" ++
    "        d = p_7.age * 2\n" ++
    "        keys.append(0 - d)\n"))
  let files := (Emit.package (← readFile "examples/emitted/ops.json") ops "ops" { package := "ops" } "sound").toOption.getD []
  let fileOf := fun (p : String) => ((files.find? (·.path == p)).map (·.content)).getD ""
  let types := fileOf "src/ops/types.py"
  check "a map is a dict, a set a frozenset, and Json a class"
    (has types "    a: dict[str, int]\n" && has types "    a: frozenset[int]\n" && has types "    a: Json\n"
      && has types "    days: frozenset[Date] | None\n" && has types "    maybe: Json | None\n")
  let runtime := fileOf "src/ops/_runtime.py"
  check "the runtime holds Json" (has runtime "class Json:")
  check "a relation's ensures may match on its output" (
    ((do moduleOf (← loaded matchRelation) "f").map (fun (py : String) => has py (
      "    match output:\n" ++
      "        case Picked(value=p):\n" ++
      "            matched = p.m == input.n\n" ++
      "        case Passed():\n" ++
      "            matched = input.n == 0\n" ++
      "    return matched\n"))).toOption == some true)
  let manifest := (Lean.Json.parse (fileOf "flow-manifest.json")).toOption.getD .null
  -- JSON as a caller might send it, which a fixture never holds: out of order, with an entry twice, with a field gone.
  let reads := casesOf ((Lean.Json.parse (fileOf "tests/fixtures/reads.json")).toOption.getD .null)
  let ofNode := fun (node : String) => reads.filter (fun c => strOf c "node" == node)
  check "a set whose elements are out of order is read, and written in order"
    ((ofNode "sets").any (fun c => valOf c "refused" == .bool false && (valOf c "json").compress != (valOf c "value").compress))
  check "a set with an element twice, and a map with a key twice, are refused"
    ((ofNode "sets").any (fun c => valOf c "refused" == .bool true && (valOf c "json").getObjVal? "a" matches .ok (.arr _))
      && (ofNode "keyed").any (fun c => valOf c "refused" == .bool true && (valOf c "json").getObjVal? "byNumber" matches .ok (.arr _)))
  check "a field left out is refused, unless it is optional"
    ((ofNode "sets").any (fun c => valOf c "refused" == .bool true && ((valOf c "json").getObjVal? "a").toOption.isNone)
      && (ofNode "keyed").any (fun c => valOf c "refused" == .bool false && ((valOf c "json").getObjVal? "days").toOption.isNone))
  let opsNodes := (ops.filter (·.name == "ops")).flatMap (·.nodes)
  check "each is what Lean makes of it" (!reads.isEmpty && reads.all (fun c =>
    match opsNodes.find? (·.name == strOf c "node") with
    | none => false
    | some n =>
      match Flow.Value.fromJson n.inTy (valOf c "json") with
      | .ok v => valOf c "refused" == .bool false && (v.toJson n.inTy).compress == (valOf c "value").compress
      | .error _ => valOf c "refused" == .bool true))
  check "and a package's tests read them" (has (fileOf "tests/test_reads.py") "codec.INPUT_FROM_JSON[(case[\"flow\"], case[\"node\"])]")
  expectEq "ops still has nothing missing" (valOf manifest "missing").compress "[]"
  expectEq "and nothing cut" (valOf manifest "cut").compress "[]"

/-- The lists of types the operation takes: a plain operation's own, and for any other, each list of one to three
of the pool that `Op.sig` accepts. A third is tried only where the first two say what it is. -/
def acceptedBy (op : Flow.Op) : List (List Flow.Ty) :=
  match op.mono? with
  | some m => [m.args.map Flow.Base.ty]
  | none =>
    let pool := Emit.probeTypes
    let ok := fun (ts : List Flow.Ty) => (op.sig ts).toOption.isSome
    let pairs := pool.flatMap (fun a => pool.map (fun b => [a, b]))
    let triples := pairs.flatMap (fun ab => match op.expects none ab with
      | some c => [ab ++ [c]]
      | none => [])
    (pool.map ([·])).filter ok ++ pairs.filter ok ++ triples.filter ok

def hasPython (op : Flow.Op) (ts : List Flow.Ty) : Bool :=
  (Emit.Op.python op ts (ts.map (fun _ => ({ expr := "x" } : Emit.Code)))).isSome

def runOps : IO Unit := do
  check "the pool has types every operation takes" (Flow.Op.all.all (fun op => !(acceptedBy op).isEmpty))
  -- An operation with no Python for any of its types is named. One with Python for some is named with the rest.
  let without := Flow.Op.all.flatMap (fun op =>
    let all := acceptedBy op
    let lacking := all.filter (fun ts => !hasPython op ts)
    if lacking.isEmpty then [] else if lacking.length == all.length then [op.name]
    else lacking.map (fun ts => s!"{op.name} ({", ".intercalate (ts.map Flow.Ty.show)})"))
  expectEq "every operation has Python" without []
  check "no name of a flow takes the place of a function of the runtime"
    (Emit.opFunctions.all (fun f => f.name.startsWith "_" || Emit.runtimeNames.contains f.name))
  let ops ← flowsOf "examples/emitted/ops.json"
  let called := (ops.flatMap (fun f =>
    f.nodes.flatMap (fun n => ((n.transform.map Emit.opsCalled).getD []) ++ ((n.ensures.map Emit.opsCalled).getD []))
      ++ f.edges.flatMap (fun e => ((e.guard.map Emit.opsCalled).getD []) ++ Emit.opsCalled e.bind))).eraseDups
  expectEq "every operation that has Python is called by a node of ops.json"
    ((Flow.Op.all.filter (fun op => (acceptedBy op).any (hasPython op) && !called.contains op)).map (·.name)) []
  let files := (Emit.package (← readFile "examples/emitted/ops.json") ops "ops" { package := "ops" } "sound").toOption.getD []
  let fileOf := fun (p : String) => ((files.find? (·.path == p)).map (·.content)).getD ""
  let runtime := fileOf "src/ops/_runtime.py"
  check "an operation Python has no one expression for is a function of the runtime, with a line saying what it gives"
    (has runtime "def replace(text: str, old: str, new: str) -> str:\n    \"\"\"" && has runtime "def parse_int(text: str) -> int | None:\n    \"\"\"")
  let text := (moduleOf ops "ops").toOption.getD ""
  check "and one it has is written where it is used" (has text ".strip(\" \\t\\r\\n\")" && has text "[::-1]")
  check "an optional of an optional is a Some or None" (has runtime "class Some(typing.Generic[T]):" && has text "first_some(")
  let manifest := (Lean.Json.parse (fileOf "flow-manifest.json")).toOption.getD .null
  expectEq "ops has nothing missing with every operation's node" (valOf manifest "missing").compress "[]"
  expectEq "and nothing cut by them" (valOf manifest "cut").compress "[]"

def shortCut : String :=
  flowOf [fnNode "a" "{ x: Int }" "| Done { b: Bool }" "Done({ b: false and group.f(in.x) })"] "provided group.f(x: Int): Bool"

def runProvided : IO Unit := do
  expectEq "every standard interface has a default, but locale's"
    ((Flow.standardProvided.filter (fun d => (Emit.standardDefault d.name).isNone)).map (·.name))
    ["locale.upper", "locale.lower", "locale.compare"]
  expectEq "the standard set is read" Flow.standardProvided.length 17
  expectEq "an interface's method is named after it" (Emit.providedFn "hash.sha256") "hash_sha256"
  -- The label
  let label ← flowsOf "examples/label.json"
  let pkg := Emit.package (← readFile "examples/label.json") label "label-file" { package := "label" } "sound"
  if let .error e := pkg then IO.println s!"  the label: {e}"
  let files := pkg.toOption.getD []
  let fileOf := fun (p : String) => ((files.find? (·.path == p)).map (·.content)).getD ""
  Tests.Emit.golden "label" files
  let order ← flowsOf "examples/order.json"
  Tests.Emit.golden "order" ((Emit.package (← readFile "examples/order.json") order "order-total" { package := "order" } "sound").toOption.getD [])
  let text := fileOf "src/label/label_file.py"
  check "the label emits, and its node takes provided"
    (has text "def label(input: LabelInput, provided: Provided) -> Labelled:\n")
  check "a call is a statement of its own, in Lean's order" (has text (
    "    answer = provided.hash_sha256(input.data)\n" ++
    "    answer_2 = provided.regex_matches(\"[.](png|jpg)$\", input.name)\n"))
  check "a node rests where an interface has no answer" (has text (
    "    try:\n" ++
    "        output = label(input, state.provided)\n") && has text (
    "    except NoAnswer as lacking:\n" ++
    "        return UnansweredCall(\"label-file\", \"label\", lacking.interface, lacking.arguments)\n"))
  check "run takes provided, or the standard interfaces" (has text
    "def run(input: LabelInput, provided: Provided | None = None) -> Rest:\n"
    && has text "    state = _State(provided=Standard() if provided is None else provided)\n")
  let provided := fileOf "src/label/provided.py"
  check "Provided has a typed method for each interface the flows call, and no other"
    (has provided "class Provided(Protocol):\n" && has provided "    def hash_sha256(self, data: bytes) -> bytes: ...\n"
      && has provided "    def regex_matches(self, pattern: str, text: str) -> bool: ...\n" && !has provided "zone_to_local")
  check "Standard has each default, marked as the binding's choice" (has provided "class Standard:\n"
    && has provided "        \"\"\"hash.sha256, by Python's hashlib: the binding's choice.\"\"\"\n        return hashlib.sha256(data).digest()\n")
  check "a contract is a check" (has provided "def _keeps_hash_sha256(data: bytes, out: bytes) -> bool:\n" && has provided "    return len(out) == 32\n")
  let manifest := (Lean.Json.parse (fileOf "flow-manifest.json")).toOption.getD .null
  expectEq "the manifest lists each default with what holds it" (valOf manifest "provided").compress
    ("[{\"default\":\"re\",\"direction\":\"flow-bind-py:standard-library\",\"held\":\"tests/test_provided.py: its type\",\"interface\":\"regex.matches\"}," ++
     "{\"default\":\"hashlib\",\"direction\":\"flow-bind-py:standard-library\",\"held\":\"tests/test_provided.py: its type, its contract, and digests Lean computes\",\"interface\":\"hash.sha256\"}]")
  let node := (Lean.Json.parse (fileOf "tests/fixtures/label-file/nodes/label.json")).toOption.getD .null
  check "a node's fixture carries the answers Lean made up, by the interface's name"
    (((valOf node "provided").getObjValAs? (Array Lean.Json) "regex.matches").toOption.isSome
      && (casesOf node).length > 3 && (casesOf node).all (fun c => (valOf c "out") != .null))
  let digests := (Lean.Json.parse (fileOf "tests/fixtures/provided/hash.sha256.json")).toOption.getD .null
  check "hash.sha256 is held to digests Lean computes" ((casesOf digests).any (fun c =>
    (valOf c "in").compress == "{\"data\":\"\"}" && (valOf c "out").compress == "\"47DEQpj8HBSa+/TImW+5JCeuQeRkm5NMpJWZG3hSuFU=\""))
  check "and the answers Lean made up for it are those digests" (has (fileOf "tests/fixtures/label-file/nodes/label.json") "47DEQpj8HBSa+/TImW+5JCeuQeRkm5NMpJWZG3hSuFU=")
  check "a default is tested apart" (has (fileOf "tests/test_provided.py") "class HashSha256Test(" && has (fileOf "tests/_given.py") "def provided(answers: dict)")
  let runs := (Lean.Json.parse (fileOf "tests/fixtures/label-file/run.json")).toOption.getD .null
  check "one run has no answers, and rests at the first call" ((casesOf runs).any (fun c =>
    strOf c "name" == "no-answers" && has (valOf c "rest").compress "\"unanswered\":\"hash.sha256\""))
  check "a contract's check is tried on results Lean judged, some that break it" ((casesOf digests).all (fun c =>
    ((valOf c "keeps").getArrVal? 0).toOption.map (fun k => valOf k "holds") == some (.bool false)))
  check "one run is one answer short, and rests at the call it lacks" ((casesOf runs).any (fun c =>
    strOf c "name" == "one-answer-short" && has (valOf c "rest").compress "\"unanswered\":\"regex.matches\""
      && ((valOf c "provided").getObjVal? "hash.sha256").toOption.isSome && ((valOf c "provided").getObjVal? "regex.matches").toOption.isNone))
  check "and the rest end, with the answers" ((casesOf runs).any (fun c => has (valOf c "rest").compress "\"ended\":\"label\""))
  -- An interface a flow declares, and Lean's order
  let short := (loaded shortCut).toOption.getD []
  let text := (moduleOf short "f").toOption.getD ""
  check "false and a call still calls, as Lean does" (has text "    answer = provided.group_f(input.x)\n" && has text "False and answer")
  let (runs, _, _) := Emit.runFixtures short (flowIn short "f")
  check "so both rest at the call" ((casesOf runs).any (fun c =>
    (valOf c "rest").compress == "{\"in\":{\"x\":0},\"node\":\"a\",\"unanswered\":\"group.f\"}"))
  let files := (Emit.package (parse shortCut) short "f" { package := "p" } "sound").toOption.getD []
  let provided := ((files.find? (·.path == "src/p/provided.py")).map (·.content)).getD ""
  check "an interface with no default has no answer until one is supplied"
    (has provided "    def group_f(self, x: int) -> bool:\n" && has provided "        raise NoAnswer(\"group.f\", x)\n")
  let shapes ← flowsOf "examples/emitted/shapes.json"
  let node := (Emit.nodeFixtures (flowIn shapes "called") (nodeIn (flowIn shapes "called") "look")).json
  check "made-up answers take the values in turn, so a guard that calls goes both ways"
    ((casesOf node).any (fun c => (valOf c "edge") == .str "is-image") && (casesOf node).any (fun c => (valOf c "edge") == .str "is-other"))
  -- Guards, binds and ensures
  let data ← flowsOf "Tests/data/provided.json"
  let guarded := (moduleOf data "guarded").toOption.getD ""
  check "a guard that calls takes provided" (has guarded ", provided: Provided) -> list[str]:\n"
    && has guarded "edges = _edges_of_look(input, output, state.provided)\n")
  let asked := (moduleOf data "asked").toOption.getD ""
  check "an ensures that calls takes provided" (has asked ", provided: Provided) -> bool:\n"
    && has asked "_ensures_ask(input, output, state.provided)")
  let hashed := (moduleOf data "uncalled").toOption.getD ""
  check "a flow that declares an interface and never calls it has no provided" (!has hashed "provided")
  let (runs, _, _) := Emit.runFixtures data (flowIn data "absurd")
  check "an interface no answer can keep the contract of leaves every run unanswered"
    ((casesOf runs).length > 1 && (casesOf runs).all (fun c => has (valOf c "rest").compress "\"unanswered\":\"my.never\""))
  let (runs, _, _) := Emit.runFixtures data (flowIn data "asked")
  check "a relation node whose ensures calls is answered once the call is"
    ((casesOf runs).any (fun c => has (valOf c "rest").compress "\"ended\":\"ask\""))

/-- A refusal that is about a name alone: two things that would share one Python name, or a name that can't be part
of a path. -/
def nameAlone (e : String) : Bool :=
  has e "would both be the Python" || has e "can't be part of a file's path" || has e "has two signatures"

def runNothingRefused : IO Unit := do
  let mut refused : List String := []
  let mut emitted := 0
  let mut files := 0
  for dir in ["examples", "examples/emitted", "examples/broken", "Tests/data"] do
    for entry in (← System.FilePath.readDir dir).qsort (fun a b => a.fileName < b.fileName) do
      if !entry.fileName.endsWith ".json" || (← entry.path.isDir) then continue
      let file := parse (← IO.FS.readFile entry.path)
      match Flow.loadFlows file with
      | .error _ => continue  -- answers, proofs and inputs, and files that are broken on purpose
      | .ok flows =>
        if flows.isEmpty then continue
        files := files + 1
        for f in flows do
          -- A flow with faults in its structure isn't one the generator is given.
          if !(Flow.faultsOf flows f).isEmpty then continue
          if (Emit.flowsFor flows f).any (fun g => !(Flow.faultsOf flows g).isEmpty) then continue
          match Emit.package file flows f.name { package := "p" } "sound" with
          | .ok _ => emitted := emitted + 1
          | .error e => if !nameAlone e then refused := refused ++ [s!"{entry.path}, {f.name}: {e}"]
  expectEq "every flow that passes the checker's structure emits, or is refused for a name alone" refused []
  check "and there are many of them" (files > 15 && emitted > 60)
  -- From the final review.
  let emits := fun (text : String) (flow : String) => match Flow.loadFlows (parse text) with
    | .ok flows => (Emit.package (parse text) flows flow { package := "p" } "sound")
    | .error e => .error s!"not loaded: {e}"
  let joins := fun (ty : String) =>
    emits (flowOf [fnNode "a" s!"\{ x: {ty}, y: {ty} }" s!"| Done \{ z: {ty} }" "Done({ z: in.x ++ in.y })"]) "f"
  expectEq "++ joins whatever the checker lets it join" ((["Text", "List Int", "Bytes"].filter (fun ty =>
    !(joins ty).toBool))) []
  let reads := (flowOf [fnNode "a" "{ x: Int }" "| Done { x: Int }" "Done({ x: in.x })"]).replace "\"name\":\"f\"" "\"name\":\"reads\""
  let paths := ((emits reads "reads").toOption.getD []).map (·.path)
  check "a flow called reads keeps its own tests" (paths.contains "tests/test_reads_flow.py" && paths.contains "tests/test_reads.py")
  check "no two files of a package share a path" (!paths.isEmpty && paths.eraseDups.length == paths.length)
  let ops ← flowsOf "examples/emitted/ops.json"
  let long := (flowIn ops "ops").nodes.flatMap (fun n => n.examples.map (fun e => (e.1.toJson n.inTy).compress.length))
  check "an example of ops.json holds a number past Python's 4,300 digits" (long.any (· > 5000))
  let said := match ((Emit.unsupported "x" : Emit.C Unit).run { names := [], used := [], hint := "" }).run {} with
    | .error e => e
    | .ok _ => ""
  check "no message says can't yet: what is left is a fault in the generator, and says so"
    (!has said "can't yet" && has said "a fault in the generator")

/-- Plan 2c: what the verb replies, and the one digest. -/
def runReply : IO Unit := do
  let file ← readFile "examples/fading-echo.json"
  let echo ← flowsOf "examples/fading-echo.json"
  let b : Emit.Binding := { package := "fading_echo" }
  let files := (Emit.package file echo "echo-text" b "sound").toOption.getD []
  let reply := Emit.reply file "echo-text" b "sound" files
  let manifest := ((files.find? (·.path == "flow-manifest.json")).map (·.content)).getD ""
  expectEq "the reply's output is the SHA-256 of the manifest" (strOf reply "output") (Emit.sha256Text manifest)
  expectEq "the reply says the verdict" (strOf reply "verdict") "sound"
  expectEq "the reply's digest is the manifest's"
    (some (strOf reply "digest")) ((parse manifest).getObjValAs? String "digest").toOption
  let corpus ← flowsOf "examples/corpus-check.json"
  let cfile ← readFile "examples/corpus-check.json"
  let cb : Emit.Binding := { package := "corpus_check" }
  let creply := Emit.reply cfile "corpus-check" cb "sound" ((Emit.package cfile corpus "corpus-check" cb "sound").toOption.getD [])
  let once := ((creply.getObjVal? "files").toOption.bind (·.getArr?.toOption)).getD #[] |>.toList.filter (fun f =>
    (f.getObjVal? "once").toOption == some (.bool true)) |>.map (fun f => strOf f "path")
  check "a body file is marked once, and no other" (once.length == 4 && once.all (fun p => has p "/bodies/"))

end Tests.EmitRest
