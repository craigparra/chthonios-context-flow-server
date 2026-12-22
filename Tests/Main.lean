import Tests.Harness
import Tests.Values
open Tests

def main : IO UInt32 := do
  Tests.Values.run
  finish
