import Flow
open Flow

def usage : String :=
"usage: flow check <file.json> [--bound N] [--json]
       flow run <file.json> <flow> <input.json> [--answers <answers.json>]"

/-- Reads a file as JSON, or says which file is wrong. -/
def readJson (path : String) : IO (Except String Lean.Json) := do
  try
    let text ← IO.FS.readFile path
    return (Lean.Json.parse text).mapError (fun e => s!"{path}: not JSON: {e}")
  catch err =>
    return .error s!"{path}: {err}"

def readFlows (path : String) : IO (Except String (List Flow.Flow)) := do
  return (← readJson path).bind (fun j => (loadFlows j).mapError (fun e => s!"{path}: {e}"))

/-- Answers from a file: `{"<node>": [{"in": …, "out": …}]}`, read by each node's types. -/
def answersFrom (flows : List Flow.Flow) (j : Lean.Json) : Answers := fun flow node input =>
  match nodeOf flows flow node, j.getObjValAs? (Array Lean.Json) node with
  | some n, .ok pairs =>
    pairs.toList.findSome? (fun pair =>
      match (pair.getObjVal? "in").bind (Value.fromJson n.inTy),
            (pair.getObjVal? "out").bind (Value.fromJson (.union n.out)) with
      | .ok i, .ok o => if i == input then some o else none
      | _, _ => none)
  | _, _ => none

def fail (message : String) : IO UInt32 := do
  IO.eprintln message
  return 2

def runCommand (file flow inputFile : String) (answersFile : Option String) : IO UInt32 := do
  match ← readFlows file with
  | .error e => fail e
  | .ok flows =>
    match findFlow flows flow.toLower with
    | none => fail s!"{file}: no flow is called {flow}"
    | some f =>
      match f.node? f.start with
      | none => fail s!"flow {f.name}: the start node {f.start} doesn't exist"
      | some start =>
        match (← readJson inputFile).bind (fun j =>
            (Value.fromJson start.inTy j).mapError (fun e => s!"{inputFile}: {e}")) with
        | .error e => fail e
        | .ok input =>
          let answers ← match answersFile with
            | none => pure (.ok (exampleAnswers flows))
            | some path => do pure ((← readJson path).map (answersFrom flows))
          match answers with
          | .error e => fail e
          | .ok answers =>
            IO.println (Run.toJson flows (exec flows f answers input (fuel flows f))).pretty
            return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["run", file, flow, input] => runCommand file flow input none
  | ["run", file, flow, input, "--answers", answers] => runCommand file flow input (some answers)
  | _ =>
    IO.println usage
    return 2
