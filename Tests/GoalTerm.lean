import Lean
import Flow.Obligations
/-! `flow_goal% "file" "flow" "id"`: the goal of one obligation of a flow file, as a term, so that a test can prove it. -/
open Lean Elab Term

def Tests.goalIn (text flow id : String) : Except String Flow.Goal := do
  let flows ← Flow.loadFlows (← Json.parse text)
  let f ← (Flow.findFlow flows flow).elim (.error s!"no flow {flow}") .ok
  let named := (Flow.claims f).map (fun c => (c.id, c.goal)) ++ (Flow.neverGoals f).map (fun (e, g) => (s!"never:{e}", g))
  (named.lookup id).elim (.error s!"no obligation {id}") .ok

elab "flow_goal% " file:str flow:str id:str : term => do
  match Tests.goalIn (← IO.FS.readFile file.getString) flow.getString id.getString with
  | .ok g => return toExpr g
  | .error e => throwError e
