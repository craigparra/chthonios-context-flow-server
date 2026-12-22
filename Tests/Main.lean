import Tests.Harness
open Tests

def main : IO UInt32 := do
  expectEq "harness" 1 1
  finish
