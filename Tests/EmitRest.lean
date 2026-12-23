import Tests.Emit
open Tests Flow

/-! `flow emit` for the rest of the graph and the runtime: bounds, what the caller supplies, `each`, every type and
operation, and provided interfaces. -/
namespace Tests.EmitRest
open Tests.Review (flowsOf)
open Tests.Emit (loaded has moduleOf graph fnNode handoff edgeJson casesOf strOf valOf flowIn nodeIn readFile expectPy)

def looping : String :=
  graph [fnNode "a" "{ n: Int }" "| Done | Go { n: Int }" "if in.n == 0 then Done else Go(in)", handoff "h" "{ n: Int }"]
    [edgeJson "again" "a" "Go" "a" "out" [("bound", .num 3), ("otherwise", .str "h")]]

def runLoop : IO Unit := do
  expectEq "the generator's version" Emit.version "0.2.0"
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

end Tests.EmitRest
