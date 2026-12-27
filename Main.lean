import Flow
import Prove
import Emit
open Flow

def usage : String :=
"usage: flow check <file.json> [--bound N] [--json] [--proofs <proofs.json>] [--no-prove]
                  [--heartbeats N] [--auto-heartbeats N] [--seconds N] [--total-seconds N]
       flow goal <file.json> <flow> <obligation>
       flow prove <file.json> <flow> <obligation> <tactics.lean>
       flow run <file.json> <flow> <input.json> [--answers <answers.json>]
       flow outline <file.json> <flow>
       flow trace <file.json> <flow> <input.json> [--answers <answers.json>]
       flow step <file.json> <flow> <node> <input.json> [--answers <answers.json>]
       flow judge <file.json> <flow> <node> <input.json> <output.json> [--answers <answers.json>]
       flow emit <file.json> <flow> [--binding <binding.json>] [--proofs <proofs.json>] [--allow-open] [--out <dir>]
       flow digest <file.json>
       flow directions"

/-- Reads a file as JSON, or says which file is wrong. -/
def readJson (path : String) : IO (Except String Lean.Json) := do
  try
    let text ← IO.FS.readFile path
    return (Lean.Json.parse text).mapError (fun e => s!"{path}: not JSON: {e}")
  catch err =>
    return .error s!"{path}: {err}"

def readFlows (path : String) : IO (Except String (List Flow.Flow)) := do
  return (← readJson path).bind (fun j => (loadFlows j).mapError (fun e => s!"{path}: {e}"))

def fail (message : String) : IO UInt32 := do
  IO.eprintln message
  return 2

/-- The answers file, when one is named. -/
def readAnswersFile (answersFile : Option String) : IO (Except String (Option Lean.Json)) := do
  match answersFile with
  | none => pure (.ok none)
  | some path => do pure ((← readJson path).map some)

def runCommand (file flow inputFile : String) (answersFile : Option String) : IO UInt32 := do
  let answers ← readAnswersFile answersFile
  match ← readFlows file, ← readJson inputFile, answers with
  | .error e, _, _ | _, .error e, _ | _, _, .error e => fail e
  | .ok flows, .ok input, .ok answers =>
    match runRequest flows flow input answers with
    | .error e => fail e
    | .ok j =>
      IO.println j.pretty
      return 0

/-- Prints what a request gives, or fails with its reason. -/
def answer (r : Except String Lean.Json) : IO UInt32 := do
  match r with
  | .error e => fail e
  | .ok j =>
    IO.println j.pretty
    return 0

def outlineCommand (file flow : String) : IO UInt32 := do
  let json ← readJson file
  let flows ← readFlows file
  answer (do outlineRequest (← flows) (Emit.digestOf (← json)) flow)

def traceCommand (file flow inputFile : String) (answersFile : Option String) : IO UInt32 := do
  let json ← readJson file
  let flows ← readFlows file
  let input ← readJson inputFile
  let answers ← readAnswersFile answersFile
  answer (do traceRequest (← flows) (Emit.digestOf (← json)) flow (← input) (← answers))

def stepCommand (file flow node inputFile : String) (answersFile : Option String) : IO UInt32 := do
  let flows ← readFlows file
  let input ← readJson inputFile
  let answers ← readAnswersFile answersFile
  answer (do stepRequest (← flows) flow node (← input) (← answers))

def judgeCommand (file flow node inputFile outputFile : String) (answersFile : Option String) : IO UInt32 := do
  let flows ← readFlows file
  let input ← readJson inputFile
  let output ← readJson outputFile
  let answers ← readAnswersFile answersFile
  answer (do judgeRequest (← flows) flow node (← input) (← output) (← answers))

/-- The cap on the values tried for one obligation. -/
def searchCap : Nat := 10000

structure CheckArgs where
  file : Option String := none
  bound : Nat := 3
  json : Bool := false
  proofs : Option String := none
  prove : Bool := true
  limits : Prove.Limits := {}

def numbered : List String := ["--bound", "--heartbeats", "--auto-heartbeats", "--seconds", "--total-seconds"]

def checkArgs : List String → CheckArgs → Except String CheckArgs
  | [], a => pure a
  | "--json" :: rest, a => checkArgs rest { a with json := true }
  | "--no-prove" :: rest, a => checkArgs rest { a with prove := false }
  | "--proofs" :: path :: rest, a => checkArgs rest { a with proofs := some path }
  | flag :: rest, a =>
    if numbered.contains flag then
      match rest with
      | n :: rest =>
        match n.toNat? with
        | some v =>
          checkArgs rest (match flag with
            | "--bound" => { a with bound := v }
            | "--heartbeats" => { a with limits := { a.limits with heartbeats := v } }
            | "--auto-heartbeats" => { a with limits := { a.limits with auto := v } }
            | "--seconds" => { a with limits := { a.limits with seconds := v } }
            | _ => { a with limits := { a.limits with total := v } })
        | none => throw s!"{flag} takes a whole number, not {n}"
      | [] => throw s!"{flag} takes a whole number"
    else if flag == "--proofs" then throw "--proofs takes a file"
    else if flag.startsWith "--" then throw s!"unknown option {flag}"
    else if a.file.isSome then throw s!"one file at a time: {flag} is a second"
    else checkArgs rest { a with file := some flag }

/-- The library the proofs are checked against, or why it can't be loaded. -/
unsafe def library : IO (Except String Lean.Environment) := do
  try return .ok (← Prove.loadEnv)
  catch e =>
    return .error s!"can't load the Lean library that proofs are checked against: {e}\nUse --no-prove to check without it."

unsafe def checkCommand (args : List String) : IO UInt32 := do
  match checkArgs args {} with
  | .error e => fail s!"{e}\n{usage}"
  | .ok { file := none, .. } => fail usage
  | .ok { file := some file, bound, json, proofs, prove, limits } =>
    let stored ← match proofs with
      | none => pure (.ok [])
      | some path => do pure ((← readJson path).bind (fun j => (Prove.readProofs j).mapError (fun e => s!"{path}: {e}")))
    match ← readFlows file, stored with
    | .error e, _ | _, .error e => fail e
    | .ok flows, .ok stored =>
      let mut checks := flows.map (fun f => checkFlow flows f bound searchCap)
      if prove then
        match ← library with
        | .error e => return ← fail e
        | .ok env =>
          let (settled, orphans) ← Prove.settle env flows checks stored limits
          checks := settled
          for p in orphans do
            IO.eprintln s!"note: the proof {p.name} is for the flow {p.flow}, which {file} doesn't have"
      if json then IO.println (Lean.Json.arr (checks.map Check.toJson).toArray).pretty
      else IO.println ("\n\n".intercalate (checks.map Check.toText))
      return if checks.any (·.status == "unsound") then 1 else 0


structure EmitArgs where
  names : List String := []
  binding : Option String := none
  proofs : Option String := none
  allowOpen : Bool := false
  out : Option String := none

def emitArgs : List String → EmitArgs → Except String EmitArgs
  | [], a => pure a
  | "--allow-open" :: rest, a => emitArgs rest { a with allowOpen := true }
  | "--binding" :: path :: rest, a => emitArgs rest { a with binding := some path }
  | "--proofs" :: path :: rest, a => emitArgs rest { a with proofs := some path }
  | "--out" :: dir :: rest, a => emitArgs rest { a with out := some dir }
  | flag :: rest, a =>
    if ["--binding", "--proofs", "--out"].contains flag then throw s!"{flag} takes a path"
    else if flag.startsWith "--" then throw s!"unknown option {flag}"
    else emitArgs rest { a with names := a.names ++ [flag] }

/-- Writes a flow as a package: its files as JSON, or into `--out`. The flow is checked first, with its proofs. One
that is unsound is refused, and one that is open is refused unless `--allow-open` is given. -/
unsafe def emitCommand (args : List String) : IO UInt32 := do
  match emitArgs args {} with
  | .error e => fail s!"{e}\n{usage}"
  | .ok { names := [file, flow], binding, proofs, allowOpen, out } =>
    let stored ← match proofs with
      | none => pure (.ok [])
      | some path => do pure ((← readJson path).bind (fun j => (Prove.readProofs j).mapError (fun e => s!"{path}: {e}")))
    let bindingJson ← match binding with
      | none => pure (.ok none)
      | some path => do pure ((← readJson path).map some)
    match ← readJson file, ← readFlows file, stored, bindingJson with
    | .error e, _, _, _ | _, .error e, _, _ | _, _, .error e, _ | _, _, _, .error e => fail e
    | .ok json, .ok flows, .ok stored, .ok bindingJson =>
      match Emit.Binding.read file bindingJson, findFlow flows flow.toLower with
      | .error e, _ => fail e
      | _, none => fail s!"no flow {flow}"
      | .ok b, some top =>
        let wanted := (flowsFor flows top).map (·.name)
        let checks ← match ← library with
          | .error e => return ← fail e
          | .ok env => do pure (← Prove.settle env flows (flows.map (fun f => checkFlow flows f 3 searchCap)) stored {}).1
        let mine := checks.filter (fun c => wanted.contains c.flow)
        if let some c := mine.find? (·.status == "unsound") then
          return ← fail s!"the flow {c.flow} is unsound, so it isn't emitted. flow check says why"
        let verdict := if mine.all (·.status == "sound") then "sound" else "open"
        if verdict == "open" && !allowOpen then
          let which := (mine.filter (·.status != "sound")).map (·.flow)
          return ← fail s!"the flow {", ".intercalate which} is open, so it isn't emitted. Prove what is open, or give --allow-open"
        match Emit.package json flows flow b verdict with
        | .error e => fail e
        | .ok files =>
          match out with
          | none =>
            IO.println (Emit.reply json flow b verdict files).pretty
            return 0
          | some dir =>
            let (written, unchanged, removed, kept) ← Emit.writeOut dir files (Emit.onceOf b)
            IO.println s!"{written} written, {unchanged} unchanged, {removed} removed, {kept} kept"
            return 0
  | .ok _ => fail usage

/-- The goal of an obligation, or of `never:<edge>`, with the contracts a proof of it may assume. -/
def goalOf (flows : List Flow.Flow) (flow id : String) : Except String (Goal × List Contract) := do
  let f ← (findFlow flows flow.toLower).elim (.error s!"no flow {flow}") .ok
  let named := (claims f).map (fun (c : Claim) => (c.id, (c.goal, c.assumes)))
    ++ (neverGoals f).map (fun (p : String × Goal) => (s!"never:{p.1}", (p.2, contractsOf f.provided p.2)))
  if !(faultsOf flows f).isEmpty then throw s!"the flow {flow} has faults, so nothing is proved about it"
  (named.lookup id).elim (.error s!"the flow {flow} has no obligation {id}. It has: {named.map (·.1)}") .ok

unsafe def goalCommand (file flow id : String) : IO UInt32 := do
  match (← readFlows file).bind (fun flows => goalOf flows flow id), ← library with
  | .error e, _ | _, .error e => fail e
  | .ok (goal, assumes), .ok env =>
    IO.println (← Prove.showStatement env goal assumes)
    return 0

/-- The modules of the library that proofs are checked against, one to a line. The image's build copies their files. -/
unsafe def libraryCommand : IO UInt32 := do
  match ← library with
  | .error e => fail e
  | .ok env =>
    for m in env.header.moduleNames do IO.println m
    return 0

unsafe def proveCommand (file flow id tacticsFile : String) : IO UInt32 := do
  let tactics : Except String String ←
    try pure (Except.ok (← IO.FS.readFile tacticsFile)) catch e => pure (Except.error s!"{tacticsFile}: {e}")
  match (← readFlows file).bind (fun flows => goalOf flows flow id), tactics, ← library with
  | .error e, _, _ | _, .error e, _ | _, _, .error e => fail e
  | .ok (goal, assumes), .ok tactics, .ok env =>
    match ← Prove.prove env goal tactics {} assumes with
    | .proved axioms =>
      IO.println (Lean.Json.mkObj [("ok", true), ("axioms", Lean.Json.arr (axioms.map (fun a => Lean.Json.str a.toString)).toArray)]).pretty
      return 0
    | .refused reason =>
      IO.println (Lean.Json.mkObj [("ok", false), ("reason", reason)]).pretty
      return 1

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "check" :: rest => checkCommand rest
  | ["goal", file, flow, id] => goalCommand file flow id
  | ["prove", file, flow, id, tactics] => proveCommand file flow id tactics
  | ["library"] => libraryCommand
  | "emit" :: rest => emitCommand rest
  -- The determined directions the generator follows, for examples/bindings/rows.json.
  | ["directions"] => do
    IO.println Emit.rowsJson.pretty
    return 0
  | ["digest", file] => do
    -- The graph's digest, as `flow emit` records it. It reads the JSON and nothing of the flows, so a file with
    -- faults has one too.
    match ← readJson file with
    | .error e => fail e
    | .ok json => IO.println (Emit.digestOf json); return 0
  | ["run", file, flow, input] => runCommand file flow input none
  | ["run", file, flow, input, "--answers", answers] => runCommand file flow input (some answers)
  | ["outline", file, flow] => outlineCommand file flow
  | ["trace", file, flow, input] => traceCommand file flow input none
  | ["trace", file, flow, input, "--answers", answers] => traceCommand file flow input (some answers)
  | ["step", file, flow, node, input] => stepCommand file flow node input none
  | ["step", file, flow, node, input, "--answers", answers] => stepCommand file flow node input (some answers)
  | ["judge", file, flow, node, input, output] => judgeCommand file flow node input output none
  | ["judge", file, flow, node, input, output, "--answers", answers] =>
    judgeCommand file flow node input output (some answers)
  | _ =>
    IO.println usage
    return 2
