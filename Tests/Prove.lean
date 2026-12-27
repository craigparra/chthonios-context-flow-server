import Tests.Harness
import Tests.Review
import Tests.Check
import Prove
open Tests Flow

/-! The prover: `flow_auto`, stored proofs, what is refused and why, and how a check is settled. -/
namespace Tests.Prove
open Tests.Review (flowsOf)
open Tests.Check (has twoGuards checkText)

def goalOf (path flow id : String) : IO (Option Goal) := do
  match findFlow (← flowsOf path) flow with
  | none => return none
  | some f =>
    return ((claims f).map (fun (c : Claim) => (c.id, c.goal)) ++ (neverGoals f).map (fun (p : String × Goal) => (s!"never:{p.1}", p.2))).lookup id

def isProved : Prove.Outcome → Bool
  | .proved _ => true
  | .refused _ => false

def reasonOf : Prove.Outcome → String
  | .proved _ => "proved"
  | .refused r => r

/-- Passes when the proof is refused and the reason has every word. -/
def expectRefused (name : String) (o : Prove.Outcome) (words : List String) : IO Unit := do
  let r := reasonOf o
  let missing := words.filter (fun w => !has r w)
  if !isProved o && missing.isEmpty then passes.modify (· + 1)
  else
    failures.modify (· + 1)
    IO.println s!"FAIL {name}\n  got: {r}\n  lacks: {missing}"

def storedIn (path : String) : IO (List Prove.Stored) := do
  match (Lean.Json.parse (← IO.FS.readFile path)).bind Prove.readProofs with
  | .ok ps => return ps
  | .error e =>
    check s!"{path} reads ({e})" false
    return []

def bys (c : Check) : List (String × String) :=
  c.obligations.map (fun (o : Obligation) => (o.id, match o.status with
    | .proved .tried => "tried"
    | .proved .auto => "auto"
    | .proved (.proof n) => n
    | .refuted _ => "refuted"
    | .unsettled _ _ => "open"))

unsafe def run : IO Unit := do
  let env ← Prove.loadEnv
  let corpus := "examples/corpus-check.json"

  -- flow_auto
  for (flow, id) in [("corpus-check", "guards:summarise-check:Summary"), ("corpus-check", "gather:check-completion"),
      ("check-item", "ensures:route-item")] do
    match ← goalOf corpus flow id with
    | none => check s!"the example has {id}" false
    | some g => check s!"flow_auto proves {id}" (isProved (← Prove.prove env g "flow_auto"))
  match ← goalOf corpus "corpus-check" "never:summarised" with
  | none => check "the example has never:summarised" false
  | some g =>
    expectRefused "flow_auto doesn't prove that a live guard is dead" (← Prove.prove env g "flow_auto") []
    -- From the review: a sorry hidden in a lemma the proof makes. The statement is false, so nothing may prove it.
    expectRefused "a sorry inside a lemma the proof makes" (← Prove.prove env g "as_aux_lemma => sorry") ["sorryAx"]
    expectRefused "a sorry inside a lemma, further in" (← Prove.prove env g "flow_intro\nexact (by as_aux_lemma => sorry)") ["sorryAx"]

  -- The order's proofs: with them, every obligation of the order is proved.
  let orderProofs ← storedIn "examples/order.proofs.json"
  expectEq "the order's proofs file names its proofs" (orderProofs.map (fun p => (p.flow, p.obligation)))
    [("order-total", "ensures:total")]
  match ← goalOf "examples/order.json" "order-total" "ensures:total", orderProofs with
  | some g, [p] =>
    match ← Prove.prove env g p.lean with
    | .proved axioms =>
      check "the stored proof proves the order's ensures" true
      expectEq "the order's proof uses none but the three standard axioms"
        (axioms.filter (fun a => !Prove.allowedAxioms.contains a)) []
    | .refused r => check s!"the stored proof proves the order's ensures ({r})" false
  | _, _ => check "the order has ensures:total and one proof" false

  -- The loan's proofs: every eligible loan goes exactly one way, and the policy holds of each answer.
  let loanProofs ← storedIn "examples/loan-approval.proofs.json"
  expectEq "the loan's proofs file names its proofs" (loanProofs.map (fun p => (p.flow, p.obligation)))
    [("loan-approval", "guards:assess:Eligible"), ("loan-approval", "ensures:assess")]
  for p in loanProofs do
    match ← goalOf "examples/loan-approval.json" p.flow p.obligation with
    | some g =>
      match ← Prove.prove env g p.lean with
      | .proved axioms =>
        check s!"the stored proof proves the loan's {p.obligation}" true
        expectEq s!"the proof of the loan's {p.obligation} uses none but the three standard axioms"
          (axioms.filter (fun a => !Prove.allowedAxioms.contains a)) []
      | .refused r => check s!"the stored proof proves the loan's {p.obligation} ({r})" false
    | none => check s!"the loan has {p.obligation}" false

/-- The echo's stored proofs. -/
unsafe def runStored : IO Unit := do
  let env ← Prove.loadEnv
  let echo := "examples/fading-echo.json"
  -- Stored proofs
  let stored ← storedIn "examples/fading-echo.proofs.json"
  expectEq "the echo's proofs file names three proofs" (stored.map (fun p => (p.flow, p.name, p.obligation)))
    [("echo-words", "fade-says-each-word-once", "ensures:fade"), ("echo-words", "join-counts-its-lines", "ensures:join"),
     ("echo-text", "join-undoes-split", "ensures:split-text")]
  match ← goalOf echo "echo-words" "ensures:fade", ← goalOf echo "echo-words" "ensures:join",
      ← goalOf echo "echo-text" "ensures:split-text", stored with
  | some fade, some join, some split, [pf, pj, ps] =>
    expectRefused "flow_auto can't prove that join undoes split" (← Prove.prove env split "flow_auto") []
    check "the stored proof proves ensures:split-text" (isProved (← Prove.prove env split ps.lean))
    expectRefused "flow_auto can't see through the echo's fold" (← Prove.prove env fade "flow_auto") []
    match ← Prove.prove env fade pf.lean with
    | .proved axioms =>
      check "the stored proof proves ensures:fade" true
      expectEq "it uses none but the three standard axioms"
        (axioms.filter (fun a => !Prove.allowedAxioms.contains a)) []
      check "and the axioms inside the lemmas it uses are found" (axioms.contains ``propext)
    | .refused r => check s!"the stored proof proves ensures:fade ({r})" false
    check "the stored proof proves ensures:join" (isProved (← Prove.prove env join pj.lean))
    expectRefused "a correct proof of another obligation doesn't count" (← Prove.prove env join pf.lean) []
    expectRefused "a proof stops at the heartbeat limit" (← Prove.prove env fade pf.lean { heartbeats := 1 }) ["heartbeat"]
    expectRefused "a proof stops at the time limit" (← Prove.prove env fade pf.lean { seconds := 0 }) ["second"]
  | _, _, _, _ => check "the echo has its three goals and three proofs" false

/-- What is refused, and why. -/
unsafe def runRefused : IO Unit := do
  let env ← Prove.loadEnv
  let corpus := "examples/corpus-check.json"
  -- What is refused
  match ← goalOf corpus "corpus-check" "guards:summarise-check:Summary" with
  | none => check "the example has the guards goal" false
  | some g =>
    let refuse := fun (name tactics : String) (words : List String) => do
      expectRefused name (← Prove.prove env g tactics) words
    refuse "sorry" "sorry" ["sorry"]
    refuse "sorry inside a proof" "flow_intro\nflow_eval at *\nsplit <;> sorry" ["sorry"]
    refuse "a proof that proves nothing" "intros\ntrivial" []
    refuse "a proof that leaves a goal" "flow_intro" ["unsolved"]
    refuse "a goal put aside" "refine ?_" []
    refuse "another statement in its place" "show True\ntrivial" []
    refuse "a command after the proof" "flow_auto\n#eval IO.println 1" ["parse"]
    refuse "a second declaration after the proof" "flow_auto\ntheorem x : True := trivial" ["parse"]
    refuse "run_tac" "run_tac (pure ())\nflow_auto" ["run_tac"]
    refuse "native_decide" "native_decide" ["native_decide"]
    refuse "decide +native" "decide +native" ["native"]
    refuse "a name from IO" "have := @IO.Process.output\nflow_auto" ["IO.Process.output"]
    refuse "a name from Lean's own machinery" "have := @Lean.Elab.Command.elabCommand\nflow_auto" ["Lean.Elab"]
    refuse "reading a file" "have s : String := include_str \"/etc/hostname\"\nflow_auto" ["include_str"]
    refuse "lifting the limit" "set_option maxHeartbeats 0 in\nflow_auto" ["set_option"]
    refuse "a name from IO by its full path" "have := @_root_.IO.Process.output\nflow_auto" ["IO.Process.output"]
    refuse "opening a namespace" "open Nat in\nflow_auto" ["open"]
    refuse "sleeping" "sleep 100\nflow_auto" ["sleep"]
    refuse "the kernel as an evaluator" "decide +kernel" ["kernel"]
    refuse "unsafe IO by name" "have := @unsafeIO\nflow_auto" ["unsafeIO"]
    refuse "a debugging sleep" "have := dbgSleep 100000 (fun _ => 1)\nflow_auto" ["dbgSleep"]
    refuse "an axiom of the compiler" "exact Lean.ofReduceBool _ _ rfl" []
    refuse "text that isn't Lean" "this is not a proof" []
    refuse "nothing at all" "" []

/-- How a check is settled. -/
unsafe def runSettle : IO Unit := do
  let env ← Prove.loadEnv
  let corpus := "examples/corpus-check.json"
  let echo := "examples/fading-echo.json"
  let stored ← storedIn "examples/fading-echo.proofs.json"
  -- Flows written before the operations check as they did.
  let old ← flowsOf corpus
  let (oldSettled, _) ← Prove.settle env old (old.map (fun f => checkFlow old f 3 10000)) []
  expectEq "the corpus flows are sound, as before the operations" (oldSettled.map (fun c => (c.flow, c.status)))
    [("check-item", "sound"), ("corpus-check", "sound")]
  check "and each obligation is proved by flow_auto" ((oldSettled.flatMap bys).all (·.2 == "auto"))

  -- Settling a check
  let flows ← flowsOf echo
  let checks := flows.map (fun f => checkFlow flows f 3 10000)
  let (settled, orphans) ← Prove.settle env flows checks stored
  expectEq "the echo with its proofs is sound" (settled.map (fun c => (c.flow, c.status)))
    [("echo-words", "sound"), ("echo-text", "sound")]
  expectEq "each obligation says how it was proved" (settled.flatMap bys)
    [("guards:fade:Echoed", "auto"), ("ensures:fade", "fade-says-each-word-once"), ("ensures:join", "join-counts-its-lines"),
     ("ensures:split-text", "join-undoes-split")]
  check "each obligation has its statement in Lean"
    ((settled.flatMap (·.obligations)).all (fun o => has o.lean "HasType" && has o.lean "∀"))
  expectEq "no proof is left over" (settled.flatMap (·.strays), orphans.map (·.name)) ([], [])

  let (bare, _) ← Prove.settle env flows checks []
  expectEq "the echo without its proofs is open" (bare.map (·.status)) ["open", "open"]
  expectEq "flow_auto still proves what it can" (bare.flatMap bys)
    [("guards:fade:Echoed", "auto"), ("ensures:fade", "open"), ("ensures:join", "open"), ("ensures:split-text", "open")]

  let wrong : Prove.Stored := { name := "a-wrong-one", flow := "Echo-Words", obligation := "ensures:fade", lean := "sorry" }
  let (mixed, _) ← Prove.settle env flows checks (wrong :: stored)
  expectEq "a proof that fails is passed over for one that proves it" (mixed.flatMap bys)
    [("guards:fade:Echoed", "auto"), ("ensures:fade", "fade-says-each-word-once"), ("ensures:join", "join-counts-its-lines"),
     ("ensures:split-text", "join-undoes-split")]
  expectEq "the proof that failed is recorded with its obligation"
    ((mixed.flatMap (·.obligations)).map (fun o => o.attempts.map (·.1)))
    [[], ["a-wrong-one"], [], []]
  let (failed, _) ← Prove.settle env flows checks [wrong]
  expectEq "a proof that fails leaves the flow open, never unsound" (failed.map (·.status)) ["open", "open"]
  check "and says why" ((failed.flatMap (·.obligations)).any (fun o => o.attempts.any (fun a => has a.2 "sorry")))

  let (late, _) ← Prove.settle env flows checks stored { total := 0 }
  expectEq "a check that is out of time leaves the rest open" (late.map (·.status)) ["open", "open"]
  check "and says that the proofs weren't tried"
    ((late.flatMap (·.obligations)).any (fun o => o.attempts.any (fun a => has a.2 "wasn't tried")))

  let extras : List Prove.Stored := [
    { name := "no-such-obligation", flow := "echo-words", obligation := "ensures:nope", lean := "flow_auto" },
    { name := "not-needed", flow := "echo-words", obligation := "guards:fade:Echoed", lean := "flow_auto" },
    { name := "no-such-flow", flow := "elsewhere", obligation := "ensures:fade", lean := "flow_auto" }]
  let (extra, orphans) ← Prove.settle env flows checks (stored ++ extras)
  expectEq "a proof of nothing the flow has, and one that isn't needed, are reported"
    (extra.flatMap (fun c => c.strays.map (·.1))) ["no-such-obligation", "not-needed"]
  expectEq "a proof for a flow the file doesn't have is handed back" (orphans.map (·.name)) ["no-such-flow"]

  -- A refuted obligation is never tried.
  let broken ← flowsOf "examples/broken/ensures-broken.json"
  let brokenChecks := broken.map (fun f => checkFlow broken f 3 10000)
  let (stillBroken, _) ← Prove.settle env broken brokenChecks
    [{ name := "hopeful", flow := "check-item", obligation := "ensures:route-item", lean := "flow_auto" }]
  expectEq "a refuted obligation stays refuted" ((stillBroken.filter (·.flow == "check-item")).flatMap bys)
    [("ensures:route-item", "refuted")]
  check "and its proof is reported as unused"
    ((stillBroken.flatMap (·.strays)).any (fun s => s.1 == "hopeful" && has s.2 "refuted"))

/-- An edge that is never taken. -/
unsafe def runDead : IO Unit := do
  let env ← Prove.loadEnv
  let corpus := "examples/corpus-check.json"
  -- An edge that is never taken
  match ← checkText "a dead guard" (twoGuards "{ n: Int }" "out.n < out.n" "out.n <= out.n") with
  | none => pure ()
  | some c =>
    expectEq "the search alone can't tell that a guard over Int never holds" c.deadEdges []
    match (Lean.Json.parse (twoGuards "{ n: Int }" "out.n < out.n" "out.n <= out.n")).bind loadFlows with
    | .error _ => check "the dead guard's flow loads" false
    | .ok fs =>
      let (cs, _) ← Prove.settle env fs [c] []
      expectEq "flow_auto proves that the guard never holds" (cs.flatMap (·.deadEdges)) ["e1"]
      expectEq "and the flow is sound" (cs.map (·.status)) ["sound"]
      check "the check's JSON lists the edge as unreached"
        (cs.any (fun c => has c.toJson.compress "\"unreached\":[\"edge e1\"]"))
  let live ← flowsOf corpus
  let (liveChecks, _) ← Prove.settle env live (live.map (fun f => checkFlow live f 3 10000)) []
  expectEq "the example has no dead edge, and is sound" (liveChecks.map (fun c => (c.status, c.deadEdges)))
    [("sound", []), ("sound", [])]

end Tests.Prove
