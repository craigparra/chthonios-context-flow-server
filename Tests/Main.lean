import Tests.Harness
import Tests.Values
import Tests.Parse
open Tests

def main : IO UInt32 := do
  Tests.Values.run
  Tests.Parse.run
  finish
