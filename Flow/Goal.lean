import Lean.ToExpr
import Flow.Graph
import Flow.Eval
/-!
A goal: what one obligation of a flow says, as data taken from the flow, and what it means for it to hold.

The search for counterexamples and the prover read the same `Goal`. The search tries `Goal.fails` on values. A proof
is a proof of `Goal.Holds`. `Goal.Holds` uses `eval`, the evaluator that runs a flow, and nothing else gives it
meaning.
-/
namespace Flow

/-- Where the outputs an obligation ranges over come from. -/
inductive Source where
  /-- A function node: what its transform gives. It has the node's output type, which the type check has shown, and
  which a proof may use. -/
  | transform (tr : Expr) (out : Fields)
  /-- Any other node: any output of its type that keeps its `ensures`. -/
  | anyOutput (out : Fields) (promise : Option Expr)
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Goal where
  /-- Every output of the case `tag` is accepted by exactly one of the edges that leave on it. `guards` has one
  entry for each of those edges, in order: its guard, or `none` when it has none. -/
  | guards (inTy : Ty) (source : Source) (tag : String) (guards : List (Option Expr))
  /-- The guard holds for no output of the case `tag`. -/
  | never (inTy : Ty) (source : Source) (tag : String) (guard : Expr)
  /-- When every place of `in.results` is filled, the node doesn't give `Wait`. -/
  | gather (inTy : Ty) (source : Source)
  /-- What the node gives keeps `ensures`. -/
  | ensures (inTy : Ty) (source : Source) (ens : Expr)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Whether an expression gives `true`. -/
def givesTrue (wd : World) (env : Env) (e : Expr) : Bool := eval wd env e == some (.bool true)

/-- Whether an edge with this guard accepts. An edge with no guard always does. -/
def accepts (wd : World) (env : Env) : Option Expr → Bool
  | none => true
  | some g => givesTrue wd env g

/-- What a guard sees: the output's payload as `out`, and the node's input as `in`. -/
def guardEnv (i p : Value) : Env := [("out", p), ("in", i)]

/-- The node may give the output `o` for the input `i`. -/
def Source.gives (s : Source) (wd : World) (i o : Value) : Prop :=
  match s with
  | .transform tr out => eval wd [("in", i)] tr = some o ∧ HasType o (.union out)
  | .anyOutput out none => HasType o (.union out)
  | .anyOutput out (some ens) => HasType o (.union out) ∧ givesTrue wd [("out", o), ("in", i)] ens = true

/-- Every place of a gathering node's input is filled. -/
def filled (i : Value) : Bool :=
  match i with
  | .record fs =>
    match fs.find? "results" with
    | some (.list places) => places.toList.all (fun p => p != Value.none)
    | _ => false
  | _ => false

/-- What a goal says in one world. -/
def Goal.HoldsIn (wd : World) : Goal → Prop
  | .guards inTy s tag gs =>
    ∀ i p, HasType i inTy → s.gives wd i (.tag tag p) → (gs.filter (accepts wd (guardEnv i p))).length = 1
  | .never inTy s tag g =>
    ∀ i p, HasType i inTy → s.gives wd i (.tag tag p) → givesTrue wd (guardEnv i p) g = false
  | .gather inTy s =>
    ∀ i p, HasType i inTy → filled i = true → ¬ s.gives wd i (.tag "Wait" p)
  | .ensures inTy s ens =>
    ∀ i o, HasType i inTy → s.gives wd i o → givesTrue wd [("out", o), ("in", i)] ens = true

/-- What a proof proves. -/
def Goal.Holds (g : Goal) : Prop := g.HoldsIn World.none

def Goal.inTy : Goal → Ty
  | .guards t _ _ _ | .never t _ _ _ | .gather t _ | .ensures t _ _ => t

/-- Where the outputs a goal ranges over come from. -/
def Goal.source : Goal → Source
  | .guards _ s _ _ | .never _ s _ _ | .gather _ s | .ensures _ s _ => s

/-- What the search tries: whether the pair of an input and an output the node may give for it breaks the goal.
`none` when the goal isn't about the pair. -/
def Goal.fails (g : Goal) (wd : World) (i o : Value) : Option Bool :=
  match g, o with
  | .guards _ _ tag gs, .tag t p => if t == tag then some ((gs.filter (accepts wd (guardEnv i p))).length != 1) else none
  | .never _ _ tag guard, .tag t p => if t == tag then some (givesTrue wd (guardEnv i p) guard) else none
  | .gather _ _, .tag t _ => if filled i then some (t == "Wait") else none
  | .ensures _ _ ens, o => some (!givesTrue wd [("out", o), ("in", i)] ens)
  | _, _ => none

/-- Where a node's outputs come from. A flow node takes no `ensures`: what it gives is what its flow ends with. -/
def sourceOf (n : Node) : Source :=
  match n.kind, n.transform with
  | .function, some tr => .transform tr n.outW
  | .flow, _ => .anyOutput n.out none
  | _, _ => .anyOutput n.out n.ensures

/-- The edges that leave the node `n` on the case `tag`. -/
def edgesOn (f : Flow) (n : Node) (tag : String) : List Edge :=
  f.edges.filter (fun e => e.src == n.name && e.onCase == tag)

/-- Exactly one edge accepts each output of the case `tag` of the node `n`. -/
def guardGoal (f : Flow) (n : Node) (tag : String) : Goal :=
  .guards n.inTy (sourceOf n) tag ((edgesOn f n tag).map (·.guard))

/-- For each edge with a guard: its name, and the goal that says the guard never holds. An edge with such a guard is
never taken. -/
def neverGoals (f : Flow) : List (String × Goal) :=
  f.edges.filterMap (fun e =>
    match e.guard, f.node? e.src with
    | some g, some n => some (e.name, .never n.inTy (sourceOf n) e.onCase g)
    | _, _ => none)

end Flow
