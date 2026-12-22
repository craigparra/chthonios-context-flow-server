/-! A small test harness: record failures, print them, and count. -/
namespace Tests

initialize failures : IO.Ref Nat ← IO.mkRef 0
initialize passes : IO.Ref Nat ← IO.mkRef 0

def check (name : String) (ok : Bool) : IO Unit := do
  if ok then passes.modify (· + 1)
  else
    failures.modify (· + 1)
    IO.println s!"FAIL {name}"

def expectEq [BEq α] [Repr α] (name : String) (got want : α) : IO Unit := do
  if got == want then passes.modify (· + 1)
  else
    failures.modify (· + 1)
    IO.println s!"FAIL {name}\n  got:  {repr got}\n  want: {repr want}"

/-- Passes when the result is an error whose text contains every given word. -/
def expectError [Repr α] (name : String) (got : Except String α) (words : List String) : IO Unit := do
  match got with
  | .ok v =>
    failures.modify (· + 1)
    IO.println s!"FAIL {name}\n  expected an error, got: {repr v}"
  | .error e =>
    let missing := words.filter (fun w => (e.splitOn w).length < 2)
    if missing.isEmpty then passes.modify (· + 1)
    else
      failures.modify (· + 1)
      IO.println s!"FAIL {name}\n  error: {e}\n  lacks: {missing}"

def finish : IO UInt32 := do
  let f ← failures.get
  let p ← passes.get
  IO.println s!"{p} passed, {f} failed"
  return if f == 0 then 0 else 1

end Tests
