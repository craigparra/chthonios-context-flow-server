import Lean
import Flow
import Prove.Lint
/-!
Proves an obligation with Lean itself.

A proof is tactics, the text after `by`. It is elaborated against the statement this program builds from the goal in
memory, `Goal.Holds goal`, so the proof can't choose what it proves. Whatever the elaboration added is then replayed
through the kernel, starting from the library as it was imported, and the proof is added as a theorem of that
statement. Only what the kernel accepts counts, and only if it rests on nothing but the three standard axioms.
-/
namespace Prove
open Lean Elab Meta

/-- A proof as it is stored: its name, the flow and obligation it is for, and its tactics. -/
structure Stored where
  name : String
  flow : String
  obligation : String
  lean : String
  deriving Inhabited

structure Limits where
  /-- As Lean's `maxHeartbeats` counts them. -/
  heartbeats : Nat := 400000
  /-- For `flow_auto`, which is tried on every open obligation, so it is given less. -/
  auto : Nat := 20000
  /-- For elaborating one proof. -/
  seconds : Nat := 60
  /-- For settling a whole file. Once it is spent, what is left stays open. -/
  total : Nat := 200

inductive Outcome where
  | proved (axioms : List Name)
  | refused (reason : String)

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def readProofs (j : Json) : Except String (List Stored) := do
  let items ← (j.getObjValAs? (Array Json) "proofs").mapError (fun _ => "a proofs file needs \"proofs\": [...]")
  items.toList.mapM (fun p => do
    let field := fun (name : String) =>
      (p.getObjValAs? String name).mapError (fun _ => s!"a proof needs the text field {name}")
    return { name := ← field "name", flow := ← field "flow", obligation := ← field "obligation", lean := ← field "lean" })

/-- The library the proofs are checked against. It needs Lean's own files and this program's: `LEAN_SYSROOT` names
the toolchain when `lean` isn't on the path, and `LEAN_PATH` holds the folder of `Flow.olean`. -/
unsafe def loadEnv : IO Environment := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  importModules #[{ module := `Flow }] {} (loadExts := true)

/-- What a proof of the goal proves. -/
def statement (goal : Flow.Goal) (assumes : List Flow.Contract := []) : Expr :=
  mkApp2 (mkConst ``Flow.Goal.Holds) (toExpr goal) (toExpr assumes)

def coreContext (limits : Limits) (tk : Option IO.CancelToken) : Core.Context :=
  { fileName := "<proof>", fileMap := default, maxHeartbeats := limits.heartbeats * 1000, cancelTk? := tk,
    currNamespace := `Flow, openDecls := [.simple `Flow []] }

def shorten (text : String) (most : Nat := 2000) : String :=
  if text.length > most then (text.take most).toString ++ " …" else text

/-- The statement as Lean prints it, with `Goal.Holds` and what it says in one world unfolded. -/
def showStatement (env : Environment) (goal : Flow.Goal) (assumes : List Flow.Contract := []) : IO String := do
  let act : CoreM Format := (do
    let e := statement goal assumes
    let e := (← unfoldDefinition? e).getD e
    -- Under the world and what it is assumed to keep, what the goal says in that world.
    forallTelescope e fun xs body => do
      let body := (← unfoldDefinition? body).getD body
      ppExpr (← mkForallFVars xs (← whnfCore body))).run'
  try
    let (f, _) ← act.toIO (coreContext {} none) { env }
    return f.pretty 100
  catch _ => return ""

/-- Every axiom the constant rests on, and `missing.<name>` for a constant the environment doesn't have. It reads
the proofs of theorems too, and what an inductive type's constructors use. -/
partial def axiomsOf (env : Kernel.Environment) (root : Name) : List Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  let mut out := []
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some ci =>
      if ci matches .axiomInfo _ then out := n :: out
      let within := match ci with
        | .inductInfo v => v.ctors
        | _ => []
      let value := ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      todo := within ++ (ci.type.getUsedConstants ++ value).toList ++ todo
    | none => out := (`missing ++ n) :: out
  return out

def theoremName : Name := `_obligation

/-- Elaborates the proof against the statement. Fails on any error, on `sorry` and on anything left unproved. -/
def elaborate (ty : Expr) (stx : Syntax) : TermElabM Expr := do
  let v ← Term.elabTermEnsuringType stx ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  let errors := (← Core.getMessageLog).toList.filter (·.severity == .error)
  if !errors.isEmpty then
    throwError "{"\n".intercalate (← errors.mapM (·.data.toString))}"
  if v.hasSorry then throwError "the proof uses sorry"
  if v.hasMVar then throwError "the proof leaves something unproved"
  return v

/-- Replays what the elaboration added onto the library as imported, adds the proof as a theorem of the statement,
and lists the axioms it rests on. -/
def kernelCheck (env after : Environment) (ty v : Expr) : IO Outcome := do
  let news : Std.HashMap Name ConstantInfo :=
    after.toKernelEnv.constants.map₂.foldl (fun m n ci => m.insert n ci) {}
  let kenv ←
    try Kernel.Environment.replay news env.toKernelEnv
    catch e => return .refused s!"the kernel refused a lemma the proof made: {shorten (toString e)}"
  match kenv.addDecl {} (.thmDecl { name := theoremName, levelParams := [], type := ty, value := v }) with
  | .error e =>
    let why ← try (e.toMessageData {}).toString catch _ => pure ""
    return .refused s!"the kernel refused the proof: {shorten why}"
  | .ok kenv =>
    let axioms := axiomsOf kenv theoremName
    match axioms.filter (fun a => !allowedAxioms.contains a) with
    | [] => return .proved axioms
    | bad => return .refused s!"the proof rests on more than the three standard axioms: {bad}"

/-- Sets the token after `seconds`, unless `done` is set first. -/
partial def timer (seconds : Nat) (tk : IO.CancelToken) (done : IO.Ref Bool) : IO Unit := do
  let start ← IO.monoMsNow
  let rec wait : IO Unit := do
    if ← done.get then return
    if (← IO.monoMsNow) - start ≥ seconds * 1000 then tk.set
    else
      IO.sleep 50
      wait
  wait

/-- Checks one proof of one goal. `tactics` is the text after `by`. -/
def prove (env : Environment) (goal : Flow.Goal) (tactics : String) (limits : Limits := {})
    (assumes : List Flow.Contract := []) : IO Outcome := do
  match Parser.runParserCategory env `term ("by\n" ++ tactics) "<proof>" with
  | .error e => return .refused s!"the proof doesn't parse as tactics: {e}"
  | .ok stx =>
    if let .error e := lint stx then return .refused e
    let ty := statement goal assumes
    let tk ← IO.CancelToken.new
    let done ← IO.mkRef false
    let watch ← IO.asTask (timer limits.seconds tk done) .dedicated
    -- An error is turned into text here, where Lean still knows the names in it.
    let act : CoreM (Except String (Expr × Environment)) := withCurrHeartbeats do
      try
        let v ← (Term.withoutErrToSorry (elaborate ty stx)).run'.run'
        return .ok (v, ← getEnv)
      catch ex => return .error (← ex.toMessageData.toString)
    let result ← (do
      match ← act.toIO (coreContext limits (some tk)) { env } with
      | (.ok (v, after), _) => kernelCheck env after ty v
      | (.error why, _) => return .refused (shorten why) : IO Outcome).toBaseIO
    done.set true
    let _ ← IO.wait watch
    match result with
    | .ok o => return o
    | .error e =>
      let why := toString e
      if ← tk.isSet then return .refused s!"the proof was stopped after {limits.seconds} seconds"
      if (why.splitOn "maximum number of heartbeats").length > 1 then
        return .refused s!"the proof was stopped at the limit of {limits.heartbeats} heartbeats"
      return .refused (shorten why)

/-- Tries `flow_auto`, then each stored proof in name order. Gives how it was proved, if it was, and each stored
proof that failed with the reason, and each that wasn't needed. -/
def settleOne (env : Environment) (goal : Flow.Goal) (assumes : List Flow.Contract) (stored : List Stored)
    (limits : Limits) (late : IO Bool) :
    IO (Option Flow.How × List (String × String) × List (String × String)) := do
  let outOfTime := s!"it wasn't tried: the check had spent its {limits.total} seconds"
  if ← late then return (none, stored.map (fun p => (p.name, outOfTime)), [])
  if let .proved _ ← prove env goal "flow_auto" { limits with heartbeats := limits.auto } assumes then
    return (some .auto, [], stored.map (fun p => (p.name, "it isn't needed: flow_auto proves it")))
  let mut failed := []
  let mut rest := stored
  while !rest.isEmpty do
    let p := rest.head!
    rest := rest.tail!
    if ← late then
      failed := (p.name, outOfTime) :: failed
      continue
    match ← prove env goal p.lean limits assumes with
    | .proved _ =>
      return (some (.proof p.name), failed.reverse,
        rest.map (fun q => (q.name, s!"it isn't needed: the proof {p.name} proves it")))
    | .refused reason => failed := (p.name, reason) :: failed
  return (none, failed.reverse, [])

def byName (ps : List Stored) : List Stored := (ps.toArray.qsort (fun a b => a.name < b.name)).toList

/-- Settles what the search left open in each check. Also gives back the proofs that name a flow the checks don't
have. A proof never makes a flow unsound: one that fails is recorded, and the obligation stays open. -/
def settle (env : Environment) (flows : List Flow.Flow) (checks : List Flow.Check) (proofs : List Stored)
    (limits : Limits := {}) : IO (List Flow.Check × List Stored) := do
  let start ← IO.monoMsNow
  let late : IO Bool := do return (← IO.monoMsNow) - start ≥ limits.total * 1000
  let names := checks.map (·.flow)
  let orphans := proofs.filter (fun p => !names.contains p.flow.toLower)
  let mut out := []
  for c in checks do
    let mine := byName (proofs.filter (·.flow.toLower == c.flow))
    let «for» := fun (id : String) => mine.filter (·.obligation == id)
    let mut strays : List (String × String) := []
    if !c.faults.isEmpty || (Flow.findFlow flows c.flow).isNone then
      out := { c with strays := mine.map (fun (p : Stored) => (p.name, "the flow has faults, so nothing is proved about it")) } :: out
      continue
    let mut obligations := []
    for o in c.obligations do
      let lean ← showStatement env o.goal o.assumes
      match o.status with
      | .unsettled _ _ =>
        let (how, failed, unused) ← settleOne env o.goal o.assumes («for» o.id) limits late
        strays := strays ++ unused
        obligations := { o with lean, attempts := failed, status := (how.map Flow.Status.proved).getD o.status } :: obligations
      | .proved _ =>
        strays := strays ++ («for» o.id).map (fun p => (p.name, "it isn't needed: every value was tried"))
        obligations := { o with lean } :: obligations
      | .refuted _ =>
        strays := strays ++ («for» o.id).map (fun p => (p.name, "the obligation is refuted, so no proof of it is tried"))
        obligations := { o with lean } :: obligations
    let mut nevers := []
    for n in c.nevers do
      let id := s!"never:{n.edge}"
      match n.status with
      | .unsettled _ _ =>
        let (how, failed, unused) ← settleOne env n.goal n.assumes («for» id) limits late
        strays := strays ++ unused ++ failed.map (fun (name, reason) => (name, s!"it doesn't prove {id}: {reason}"))
        nevers := { n with status := (how.map Flow.Status.proved).getD n.status } :: nevers
      | .proved _ =>
        strays := strays ++ («for» id).map (fun p => (p.name, "it isn't needed: every value was tried"))
        nevers := n :: nevers
      | .refuted _ =>
        strays := strays ++ («for» id).map (fun p => (p.name, "the guard holds for some output, so the edge is taken"))
        nevers := n :: nevers
    let known := c.obligations.map (·.id) ++ c.nevers.map (fun n => s!"never:{n.edge}")
    strays := strays ++ (mine.filter (fun p => !known.contains p.obligation)).map
      (fun p => (p.name, s!"the flow has no obligation {p.obligation}"))
    let settled := obligations.reverse
    let found := strays
    let inOrder := mine.filterMap (fun (p : Stored) => found.find? (·.1 == p.name))
    out := { c with obligations := settled, nevers := nevers.reverse, strays := inOrder,
                    status := Flow.statusOf c.faults settled } :: out
  return (out.reverse, orphans)

end Prove
