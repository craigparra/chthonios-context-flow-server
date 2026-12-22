import Tests.Harness
import Tests.Values
import Tests.Parse
import Tests.Eval
open Tests

def main : IO UInt32 := do
  Tests.Values.run
  Tests.Parse.run
  Tests.Eval.run
  finish
