import Tests.Harness
import Flow.Report
import Flow.Command
open Tests Flow

namespace Tests.Check

def has (text word : String) : Bool := (text.splitOn word).length > 1

def checksOf (file : String) (bound : Nat := 3) (capOf : Nat := 10000) : IO (List Check) := do
  let text ← IO.FS.readFile s!"examples/{file}"
  match (Lean.Json.parse text).bind loadFlows with
  | .error e =>
    check s!"{file} loads ({e})" false
    return []
  | .ok flows => return flows.map (fun f => checkFlow flows f bound capOf)

/-- A flow with one function node that passes its input on, and two guarded edges on its one case. -/
def twoGuards (inTy guard1 guard2 : String) : String :=
  "{\"flows\":[{\"name\":\"t\",\"start\":\"a\",\"nodes\":[" ++
  "{\"name\":\"a\",\"kind\":\"function\",\"in\":\"" ++ inTy ++ "\",\"out\":\"| P " ++ inTy ++ "\",\"transform\":\"P(in)\"}," ++
  "{\"name\":\"h1\",\"kind\":\"handoff\",\"in\":\"" ++ inTy ++ "\"}," ++
  "{\"name\":\"h2\",\"kind\":\"handoff\",\"in\":\"" ++ inTy ++ "\"}]," ++
  "\"edges\":[{\"name\":\"e1\",\"from\":\"a\",\"case\":\"P\",\"to\":\"h1\",\"guard\":\"" ++ guard1 ++ "\",\"bind\":\"out\"}," ++
  "{\"name\":\"e2\",\"from\":\"a\",\"case\":\"P\",\"to\":\"h2\",\"guard\":\"" ++ guard2 ++ "\",\"bind\":\"out\"}]}]}"

def checkText (name src : String) (cap : Nat := 10000) : IO (Option Check) := do
  match (Lean.Json.parse src).bind loadFlows with
  | .error e =>
    check s!"{name} loads ({e})" false
    return none
  | .ok flows =>
    let cs := flows.map (fun f => checkFlow flows f 3 cap)
    expectEq s!"{name}: no faults" (cs.flatMap (fun c => c.faults.map (·.message))) []
    return cs.head?

def kindOfStatus : Status → String
  | .proved _ => "proved"
  | .refuted _ => "refuted"
  | .unsettled _ _ => "open"

def counter (c : Check) (kind : String) : Option Lean.Json :=
  c.obligations.findSome? (fun o =>
    match o.status with
    | .refuted j => if o.kind == kind then some j else none
    | _ => none)

def sumOf (j : Lean.Json) : Option Int :=
  match (j.getObjVal? "out").bind (·.getObjVal? "value") with
  | .ok v =>
    match v.getObjValAs? Int "passed", v.getObjValAs? Int "failed" with
    | .ok p, .ok f => some (p + f)
    | _, _ => none
  | .error _ => none

def run : IO Unit := do
  let good ← checksOf "corpus-check.json"
  expectEq "the example: no faults" (good.flatMap (fun c => c.faults.map (·.message))) []
  expectEq "the example: each flow is open" (good.map (·.status)) ["open", "open"]
  expectEq "the example: nothing is refuted"
    ((good.flatMap (·.obligations)).filter (fun o => kindOfStatus o.status == "refuted")).length 0
  for kind in ["guards", "gather", "ensures"] do
    check s!"the example: has an obligation of kind {kind}" ((good.flatMap (·.obligations)).any (·.kind == kind))
  check "the example: a guards statement is in the flow language"
    ((good.flatMap (·.obligations)).any (fun o => o.statement ==
      "for every out of case Summary: exactly one of (0 < out.passed + out.failed), (out.passed + out.failed <= 0)"))
  expectEq "the example: the guards obligation names its node and case"
    (((good.flatMap (·.obligations)).filter (·.kind == "guards")).map (fun o => (o.id, o.subject)))
    [("guards:summarise-check:Summary", "summarise-check")]

  -- The order. Three lines of two SKUs: 3 at 1.005, 1 at 12.50 and 2 at 1.005 are 17.525, which is 17.52 at two
  -- places, half to even. It was placed at 23:30 two hours behind UTC, so on the 24th, and is due 30 days later.
  let order ← checksOf "order.json"
  expectEq "the order: no faults" (order.flatMap (fun c => c.faults.map (·.message))) []
  expectEq "the order: its obligations" (order.map (fun c => (c.flow, c.obligations.map (·.id))))
    [("order-total", ["ensures:total"])]
  expectEq "the order: nothing is refuted"
    ((order.flatMap (·.obligations)).filter (fun o => kindOfStatus o.status == "refuted")).length 0
  match (Lean.Json.parse (← IO.FS.readFile "examples/order.json")).bind loadFlows,
      Lean.Json.parse (← IO.FS.readFile "examples/order-in.json") with
  | .ok flows, .ok input =>
    let rest := fun (input : Lean.Json) => (runRequest flows "order-total" input none).map
        (fun j => ((j.getObjVal? "rest").map (·.compress)).toOption.getD "") |>.toOption
    expectEq "the order: the total, the due date and the units of each SKU" (rest input)
      (some (Lean.Json.mkObj [("case", "Priced"), ("ended", "total"), ("value", Lean.Json.mkObj
        [("total", "17.52"), ("due", "2027-01-23"), ("units", Lean.Json.mkObj [("ink", (1 : Nat)), ("pen", (5 : Nat))])])]).compress)
    check "the order: no lines is handed off"
      (has ((rest (input.setObjVal! "lines" (Lean.Json.arr #[]))).getD "") "\"handedOff\":\"empty-order\"")
    check "the order: terms past UInt8 are refused"
      ((runRequest flows "order-total" (input.setObjVal! "terms" (256 : Nat)) none).toOption.isNone)
  | .error e, _ => check s!"the order loads ({e})" false
  | _, .error e => check s!"the order's input loads ({e})" false

  -- The loan. An application that meets the policy is approved up to the limit and goes to a credit officer above it.
  -- One that doesn't is declined with each rule it breaks.
  let loan ← checksOf "loan-approval.json"
  expectEq "the loan: no faults" (loan.flatMap (fun c => c.faults.map (·.message))) []
  expectEq "the loan: the search leaves these open"
    (loan.map (fun c => (c.flow, c.obligations.map (fun o => (o.id, kindOfStatus o.status)))))
    [("loan-approval", [("guards:assess:Eligible", "open"), ("ensures:assess", "open"), ("ensures:approve", "open")])]
  match (Lean.Json.parse (← IO.FS.readFile "examples/loan-approval.json")).bind loadFlows,
      Lean.Json.parse (← IO.FS.readFile "examples/loan-approval-in.json") with
  | .ok flows, .ok input =>
    let rest := fun (input : Lean.Json) => ((runRequest flows "loan-approval" input none).map
        (fun j => ((j.getObjVal? "rest").map (·.compress)).toOption.getD "")).toOption.getD ""
    check "the loan: it is approved" (has (rest input) "\"case\":\"Approved\"")
    check "the loan: the limit itself is approved" (has (rest (input.setObjVal! "amount" "50000")) "\"case\":\"Approved\"")
    check "the loan: a cent above the limit goes to a credit officer"
      (has (rest (input.setObjVal! "amount" "50000.01")) "\"handedOff\":\"credit-officer\"")
    check "the loan: 300 to spare is enough" (has (rest (input.setObjVal! "expenses" "4740.00")) "\"case\":\"Approved\"")
    check "the loan: a cent less is declined, and says so"
      (has (rest (input.setObjVal! "expenses" "4740.01")) "\"reasons\":[{\"tag\":\"TooLittleToSpare\"}]")
  | .error e, _ => check s!"the loan loads ({e})" false
  | _, .error e => check s!"the loan's input loads ({e})" false

  -- The fading echo. `echo-words` takes pieces, where an empty piece isn't a word. `echo-text` splits a text and
  -- runs `echo-words`. Each line drops the last word of the one before, and keeps the delimiters as written.
  let echo ← checksOf "fading-echo.json"
  expectEq "the echo: no faults" (echo.flatMap (fun c => c.faults.map (·.message))) []
  expectEq "the echo: the search leaves these open"
    (echo.map (fun c => (c.flow, c.obligations.map (fun o => (o.id, kindOfStatus o.status)))))
    [("echo-words", [("guards:fade:Echoed", "open"), ("ensures:fade", "open"), ("ensures:join", "open")]),
     ("echo-text", [("ensures:split-text", "open")])]
  match (Lean.Json.parse (← IO.FS.readFile "examples/fading-echo.json")).bind loadFlows with
  | .error e => check s!"the echo loads ({e})" false
  | .ok flows =>
    let rest := fun (flow : String) (input : Lean.Json) => (runRequest flows flow input none).map
        (fun j => ((j.getObjVal? "rest").map (·.compress)).toOption.getD "") |>.toOption
    let spokenAt := fun (node : String) (lines : Nat) (text : String) =>
      some (Lean.Json.mkObj [("case", "Spoken"), ("ended", node),
        ("value", Lean.Json.mkObj [("lines", lines), ("text", text)])]).compress
    let spoken := spokenAt "join"
    let say := fun (words : List String) => rest "echo-words" (Lean.Json.mkObj
      [("joiner", " "), ("separator", "\n"), ("words", Lean.Json.arr (words.map Lean.Json.str).toArray)])
    let sayText := fun (fields : List (String × Lean.Json)) => rest "echo-text" (Lean.Json.mkObj fields)
    expectEq "the echo: three words fade to one" (say ["one", "two", "three"]) (spoken 3 "one two three\none two\none")
    expectEq "the echo: one word is said once" (say ["one"]) (spoken 1 "one")
    check "the echo: no words says nothing" (has ((say []).getD "") "\"handedOff\":\"silent\"")
    expectEq "the echo: an empty piece isn't a word, and keeps its joiner" (say ["", "a", "", "b"])
      (spoken 2 " a  b\n a")
    expectEq "the echo: text keeps a repeated delimiter" (sayText [("text", "one  two three")])
      (spokenAt "echo" 3 "one  two three\none  two\none")
    expectEq "the echo: text with its own delimiter, at the edge too"
      (sayText [("text", ",a,,b"), ("delimiter", ",")]) (spokenAt "echo" 2 ",a,,b\n,a")
    expectEq "the echo: text with its own separator, and a trailing delimiter"
      (sayText [("text", "one two "), ("separator", " / ")]) (spokenAt "echo" 2 "one two / one")
    expectEq "the echo: a delimiter of several characters" (sayText [("text", "a--b"), ("delimiter", "--")])
      (spokenAt "echo" 2 "a--b\na")
    expectEq "the echo: an empty delimiter leaves one word" (sayText [("text", "a b"), ("delimiter", "")])
      (spokenAt "echo" 1 "a b")
    check "the echo: only delimiters says nothing" (has ((sayText [("text", "   ")]).getD "") "\"handedOff\":\"silent\"")
    check "the echo: no text says nothing" (has ((sayText [("text", "")]).getD "") "\"handedOff\":\"silent\"")

  for (file, want) in [("guards-overlap", (1 : Int)), ("guards-gap", -1)] do
    let cs ← checksOf s!"broken/{file}.json"
    match cs.find? (·.flow == "corpus-check") with
    | none => check s!"{file}: has the flow" false
    | some c =>
      expectEq s!"{file}: is unsound" c.status "unsound"
      expectEq s!"{file}: the counterexample's passed + failed" ((counter c "guards").bind sumOf) (some want)
      if file == "guards-gap" then
        check "guards-gap: the text names the case and prints the counterexample"
          (has c.toText "Summary" && has c.toText "refuted" && has c.toText "counterexample" && has c.toText "\"passed\"")

  let gw ← checksOf "broken/gather-waits-when-full.json"
  match gw.find? (·.flow == "corpus-check") with
  | none => check "gather-waits-when-full: has the flow" false
  | some c =>
    expectEq "gather-waits-when-full: is unsound" c.status "unsound"
    expectEq "gather-waits-when-full: the output of the counterexample is Wait"
      (((counter c "gather").bind (fun j => ((j.getObjVal? "out").bind (·.getObjValAs? String "tag")).toOption))) (some "Wait")

  let eb ← checksOf "broken/ensures-broken.json"
  match eb.find? (·.flow == "check-item") with
  | none => check "ensures-broken: has the flow" false
  | some c =>
    expectEq "ensures-broken: is unsound" c.status "unsound"
    check "ensures-broken: the ensures obligation is refuted" (counter c "ensures").isSome

  match ← checkText "two Bool fields" (twoGuards "{ x: Bool, y: Bool }" "out.x and out.y" "not (out.x and out.y)") with
  | none => pure ()
  | some c =>
    expectEq "two Bool fields: the guards are proved" (c.obligations.map (fun o => kindOfStatus o.status)) ["proved"]
    expectEq "two Bool fields: the flow is sound" c.status "sound"
  match ← checkText "two Bool fields that overlap" (twoGuards "{ x: Bool, y: Bool }" "out.x" "out.y") with
  | none => pure ()
  | some c => expectEq "two Bool fields that overlap: refuted" (c.obligations.map (fun o => kindOfStatus o.status)) ["refuted"]
  match ← checkText "an Int" (twoGuards "{ n: Int }" "0 < out.n" "out.n <= 0") with
  | none => pure ()
  | some c =>
    expectEq "an Int: the guards are open" (c.obligations.map (fun o => kindOfStatus o.status)) ["open"]
    expectEq "an Int: the flow is open" c.status "open"
  match ← checkText "lists of lists" (twoGuards "{ xs: List (List Int) }" "length(out.xs) == 0" "0 < length(out.xs)") 5 with
  | none => pure ()
  | some c =>
    expectEq "lists of lists, cap 5: open, five tried, cut short"
      (c.obligations.map (fun o => match o.status with
        | .unsettled n cut => (n, cut)
        | _ => (0, false))) [(5, true)]
    check "lists of lists, cap 5: the text says the search was cut short" (has c.toText "cut short")

  match good.find? (·.flow == "corpus-check") with
  | none => check "the example has corpus-check" false
  | some c =>
    let j := c.toJson
    for field in ["flow", "status", "faults", "obligations", "unreached"] do
      check s!"toJson has {field}" (j.getObjVal? field).toOption.isSome
    expectEq "toJson: an open obligation says how many were tried"
      ((j.getObjValAs? (Array Lean.Json) "obligations").toOption.map (fun os =>
        os.toList.all (fun o => (o.getObjValAs? String "status").toOption == some "open"
          && (o.getObjValAs? Nat "searched").toOption.isSome))) (some true)

end Tests.Check
