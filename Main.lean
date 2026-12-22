import Flow

def usage : String :=
"usage: flow check <file.json> [--bound N] [--json]
       flow run <file.json> <flow> <input.json> [--answers <answers.json>]"

def main (_args : List String) : IO UInt32 := do
  IO.println usage
  return 2
