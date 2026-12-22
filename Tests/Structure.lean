import Tests.Harness
import Flow.Graph
import Flow.Structure
open Tests Flow

namespace Tests.Structure

def load (file : String) : IO (Except String (List Flow.Flow)) := do
  let text ← IO.FS.readFile s!"examples/{file}"
  return (Lean.Json.parse text).bind loadFlows

def has (text word : String) : Bool := (text.splitOn word).length > 1

/-- The broken file gives `count` faults in `flow`, one of them about `subject` and mentioning `word`. -/
def expectFault (file flow subject word : String) (count : Nat := 1) : IO Unit := do
  match ← load s!"broken/{file}.json" with
  | .error e => check s!"{file}: loads ({e})" false
  | .ok flows =>
    match flows.find? (·.name == flow) with
    | none => check s!"{file}: has the flow {flow}" false
    | some f =>
      let faults := faultsOf flows f
      let shown := faults.map (fun x => s!"{x.subject}: {x.message}")
      if faults.length != count then
        expectEq s!"{file}: the number of faults" shown [s!"{count} faults"]
      else if !(faults.any (fun x => x.subject == subject && has x.message word)) then
        expectEq s!"{file}: a fault about {subject} that says {word}" shown []
      else check file true

def run : IO Unit := do
  match ← load "corpus-check.json" with
  | .error e => expectEq "corpus-check.json loads" e ""
  | .ok flows =>
    expectEq "corpus-check.json has two flows" (flows.map (·.name)) ["check-item", "corpus-check"]
    for f in flows do
      expectEq s!"{f.name} has no faults" ((faultsOf flows f).map (fun x => s!"{x.subject}: {x.message}")) []
      expectEq s!"{f.name} has no unreached nodes" (unreached f) []

  let main := "corpus-check"
  let item := "check-item"
  expectFault "node-twice" main "report" "twice"
  expectFault "edge-twice" main "summarised" "twice"
  expectFault "flow-twice" item "check-item" "twice"
  expectFault "unknown-node" main "summarised" "nowhere"
  expectFault "no-start" main "corpus-check" "start"
  expectFault "function-without-transform" item "route-item" "transform"
  expectFault "relation-without-ensures" main "summarise-check" "ensures"
  expectFault "handoff-with-out" main "report" "handoff"
  expectFault "flow-node-without-flow" main "summarise-check" "flow"
  expectFault "effect-with-transform" main "summarise-check" "transform"
  expectFault "transform-wrong-type" item "route-item" "transform"
  expectFault "ensures-not-bool" item "route-item" "ensures"
  expectFault "example-wrong-type" main "summarise-check" "example"
  expectFault "example-extra-field" main "summarise-check" "note"
  expectFault "ends-unknown-case" main "summarise-check" "Nope"
  expectFault "case-named-wait" main "summarise-check" "Wait"
  expectFault "case-without-edge" main "summarise-check" "Failed"
  expectFault "end-with-edge" main "summarise-check" "Failed"
  expectFault "two-edges-one-unguarded" main "summarise-check" "guard"
  expectFault "guard-not-bool" main "summarised" "guard"
  expectFault "each-not-list" main "split" "each"
  expectFault "bind-wrong-type" main "summarised" "bind"
  expectFault "bound-without-otherwise" main "summarised" "otherwise"
  expectFault "otherwise-without-bound" main "summarised" "bound"
  expectFault "otherwise-wrong-type" main "summarised" "otherwise"
  expectFault "cycle-without-bound" main "again" "cycle"
  expectFault "each-without-via" main "split" "via"
  expectFault "each-to-plain-node" main "split" "gather" 2
  expectFault "gather-wrong-in" main "split" "gather"
  expectFault "each-bind-wrong-type" main "split" "bind"
  expectFault "each-with-bound" main "split" "bound"
  expectFault "plain-edge-into-gather" main "back" "gather"
  expectFault "flows-in-a-cycle" item "again" "cycle"
  expectFault "flows-in-a-cycle" main "split" "cycle"
  expectFault "flow-node-wrong-in" main "one-item" "in"
  expectFault "flow-node-lacks-case" main "one-item" "Failed"
  expectFault "ends-two-types" item "check-unit" "Failed"

  match ← load "broken/unreached-node.json" with
  | .ok flows =>
    let f := flows.find? (·.name == main)
    expectEq "a node nothing leads to is unreached" (f.map unreached) (some ["orphan"])
    expectEq "and it is no fault" (f.map (fun f => (faultsOf flows f).length)) (some 0)
  | .error e => expectEq "unreached-node.json loads" e ""
  match ← load "broken/node-twice.json" with
  | .ok flows => expectEq "names are lower-cased" ((flows.find? (·.name == main)).map (fun f => (f.nodes.filter (·.name == "report")).length)) (some 2)
  | .error e => expectEq "node-twice.json loads" e ""

  expectError "a file that isn't JSON" (← load "broken/not-json.json") []
  expectError "a file without flows" (← load "broken/no-flows.json") ["flows"]
  expectError "a node without a kind is named" (← load "broken/node-without-kind.json") ["flow corpus-check", "node report", "kind"]
  expectError "a type that doesn't parse is named" (← load "broken/bad-type-text.json") ["flow corpus-check", "node report", "field in", "line 1"]

end Tests.Structure
