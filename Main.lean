import Flow
open Flow

def usage : String :=
"usage: flow check <file.json> [--bound N] [--json]
       flow run <file.json> <flow> <input.json> [--answers <answers.json>]
       flow step <file.json> <flow> <node> <input.json>
       flow judge <file.json> <flow> <node> <input.json> <output.json>"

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

def runCommand (file flow inputFile : String) (answersFile : Option String) : IO UInt32 := do
  let answers ← match answersFile with
    | none => pure (.ok none)
    | some path => do pure ((← readJson path).map some)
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

def stepCommand (file flow node inputFile : String) : IO UInt32 := do
  let flows ← readFlows file
  let input ← readJson inputFile
  answer (do stepRequest (← flows) flow node (← input))

def judgeCommand (file flow node inputFile outputFile : String) : IO UInt32 := do
  let flows ← readFlows file
  let input ← readJson inputFile
  let output ← readJson outputFile
  answer (do judgeRequest (← flows) flow node (← input) (← output))

/-- The cap on the values tried for one obligation. -/
def searchCap : Nat := 10000

structure CheckArgs where
  file : Option String := none
  bound : Nat := 3
  json : Bool := false

def checkArgs : List String → CheckArgs → Except String CheckArgs
  | [], a => pure a
  | "--json" :: rest, a => checkArgs rest { a with json := true }
  | "--bound" :: n :: rest, a =>
    match n.toNat? with
    | some b => checkArgs rest { a with bound := b }
    | none => throw s!"--bound takes a whole number, not {n}"
  | ["--bound"], _ => throw "--bound takes a whole number"
  | x :: rest, a =>
    if x.startsWith "--" then throw s!"unknown option {x}"
    else if a.file.isSome then throw s!"one file at a time: {x} is a second"
    else checkArgs rest { a with file := some x }

def checkCommand (args : List String) : IO UInt32 := do
  match checkArgs args {} with
  | .error e => fail s!"{e}\n{usage}"
  | .ok { file := none, .. } => fail usage
  | .ok { file := some file, bound, json } =>
    match ← readFlows file with
    | .error e => fail e
    | .ok flows =>
      let checks := flows.map (fun f => checkFlow flows f bound searchCap)
      if json then IO.println (Lean.Json.arr (checks.map Check.toJson).toArray).pretty
      else IO.println ("\n\n".intercalate (checks.map Check.toText))
      return if checks.any (·.status == "unsound") then 1 else 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "check" :: rest => checkCommand rest
  | ["run", file, flow, input] => runCommand file flow input none
  | ["run", file, flow, input, "--answers", answers] => runCommand file flow input (some answers)
  | ["step", file, flow, node, input] => stepCommand file flow node input
  | ["judge", file, flow, node, input, output] => judgeCommand file flow node input output
  | _ =>
    IO.println usage
    return 2
