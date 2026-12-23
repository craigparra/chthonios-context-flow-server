import Flow.Proofs.Lemmas
import Flow.Theorems.World
import Flow.Theorems.Guards
/-!
What the search finds is true of the statement a proof proves.

The search evaluates in the world that answers nothing, and only goals that call no provided interface. Such a
goal's expressions give the same value in every world, so a counterexample found there is one in every world, and a
world that fits exists.
-/
namespace Flow

mutual
/-- An expression that calls no provided interface gives the same value in every world. -/
theorem eval_calls_nil : ∀ (e : Expr) (w w' : World) (env : Env), e.calls = [] → eval w env e = eval w' env e
  | .lit _, _, _, _, _ => by simp only [eval]
  | .scalar _ _, _, _, _, _ => by simp only [eval]
  | .var _, _, _, _, _ => by simp only [eval]
  | .field e _, w, w', env, h => by
    simp only [eval, eval_calls_nil e w w' env (by simpa [Expr.calls] using h)]
  | .record efs, w, w', env, h => by
    simp only [eval, evalFields_calls_nil efs w w' env (by simpa [Expr.calls] using h)]
  | .tag _ p, w, w', env, h => by
    simp only [eval, eval_calls_nil p w w' env (by simpa [Expr.calls] using h)]
  | .ite c t e, w, w', env, h => by
    simp only [Expr.calls, List.append_eq_nil_iff] at h
    simp only [eval, eval_calls_nil c w w' env h.1.1, eval_calls_nil t w w' env h.1.2, eval_calls_nil e w w' env h.2]
  | .matchOn e arms, w, w', env, h => by
    simp only [Expr.calls, List.append_eq_nil_iff] at h
    simp only [eval, eval_calls_nil e w w' env h.1]
    split
    · exact evalArms_calls_nil arms w w' env _ _ h.2
    · rfl
  | .letIn x e body, w, w', env, h => by
    simp only [Expr.calls, List.append_eq_nil_iff] at h
    simp only [eval, eval_calls_nil e w w' env h.1]
    split
    · exact eval_calls_nil body w w' _ h.2
    · rfl
  | .bin _ l r, w, w', env, h => by
    simp only [Expr.calls, List.append_eq_nil_iff] at h
    simp only [eval, eval_calls_nil l w w' env h.1, eval_calls_nil r w w' env h.2]
  | .not e, w, w', env, h => by
    simp only [eval, eval_calls_nil e w w' env (by simpa [Expr.calls] using h)]
  | .listOp op xs x body, w, w', env, h => by
    simp only [Expr.calls, List.append_eq_nil_iff] at h
    have hb : (fun v => eval w ((x, v) :: env) body) = (fun v => eval w' ((x, v) :: env) body) :=
      funext fun v => eval_calls_nil body w w' _ h.2
    simp only [eval, eval_calls_nil xs w w' env h.1, hb]
  | .length xs, w, w', env, h => by
    simp only [eval, eval_calls_nil xs w w' env (by simpa [Expr.calls] using h)]
  | .fold xs init acc x body, w, w', env, h => by
    simp only [Expr.calls, List.append_eq_nil_iff] at h
    have hb : (fun a v => eval w ((x, v) :: (acc, a) :: env) body) = (fun a v => eval w' ((x, v) :: (acc, a) :: env) body) :=
      funext fun a => funext fun v => eval_calls_nil body w w' _ h.2
    simp only [eval, eval_calls_nil xs w w' env h.1.1, eval_calls_nil init w w' env h.1.2, hb]
  | .listLit es, w, w', env, h => by
    simp only [eval, evalList_calls_nil es w w' env (by simpa [Expr.calls] using h)]
  | .call _ args, w, w', env, h => by
    simp only [eval, evalList_calls_nil args w w' env (by simpa [Expr.calls] using h)]
  | .provided _ _ _ _, _, _, _, h => by simp [Expr.calls] at h
theorem evalFields_calls_nil : ∀ (efs : EFields) (w w' : World) (env : Env), efs.calls = [] →
    evalFields w env efs = evalFields w' env efs
  | .nil, _, _, _, _ => by simp only [evalFields]
  | .cons _ e rest, w, w', env, h => by
    simp only [EFields.calls, List.append_eq_nil_iff] at h
    simp only [evalFields, eval_calls_nil e w w' env h.1, evalFields_calls_nil rest w w' env h.2]
theorem evalList_calls_nil : ∀ (es : Exprs) (w w' : World) (env : Env), es.calls = [] →
    evalList w env es = evalList w' env es
  | .nil, _, _, _, _ => by simp only [evalList]
  | .cons e rest, w, w', env, h => by
    simp only [Exprs.calls, List.append_eq_nil_iff] at h
    simp only [evalList, eval_calls_nil e w w' env h.1, evalList_calls_nil rest w w' env h.2]
theorem evalArms_calls_nil : ∀ (arms : Arms) (w w' : World) (env : Env) (n : String) (p : Value), arms.calls = [] →
    evalArms w env n p arms = evalArms w' env n p arms
  | .nil, _, _, _, _, _, _ => by simp only [evalArms]
  | .cons _ x body rest, w, w', env, n, p, h => by
    simp only [Arms.calls, List.append_eq_nil_iff] at h
    simp only [evalArms, eval_calls_nil body w w' _ h.1, evalArms_calls_nil rest w w' env n p h.2]
end

theorem givesTrue_calls_nil {e : Expr} (w w' : World) (env : Env) (h : e.calls = []) :
    givesTrue w env e = givesTrue w' env e := by
  simp only [givesTrue, eval_calls_nil e w w' env h]

theorem Source.gives_calls_nil {s : Source} (w w' : World) {i o : Value} (h : s.calls = [])
    (hg : s.gives w i o) : s.gives w' i o := by
  cases s with
  | transform tr out =>
    simp only [Source.gives, Source.calls] at *
    exact ⟨eval_calls_nil tr w' w _ h ▸ hg.1, hg.2⟩
  | anyOutput out promise =>
    cases promise with
    | none => simpa [Source.gives] using hg
    | some ens =>
      simp only [Source.gives, Source.calls] at *
      exact ⟨hg.1, givesTrue_calls_nil w' w _ h ▸ hg.2⟩

theorem accepts_calls_nil (w w' : World) (env : Env) :
    ∀ (g : Option Expr), (match g with | some e => e.calls | none => []) = [] → accepts w env g = accepts w' env g
  | none, _ => rfl
  | some e, h => by simp only [accepts, givesTrue_calls_nil w w' env h]

theorem Goal.fails_calls_nil {g : Goal} (w w' : World) (i o : Value) (h : g.calls = []) :
    g.fails w i o = g.fails w' i o := by
  cases g with
  | guards inTy s tag gs =>
    simp only [Goal.calls, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
    have hf : gs.filter (accepts w (guardEnv i (match o with | .tag _ p => p | v => v))) =
        gs.filter (accepts w' (guardEnv i (match o with | .tag _ p => p | v => v))) :=
      List.filter_congr fun g hg => accepts_calls_nil w w' _ g (h.2 g hg)
    cases o <;> simp only [Goal.fails]
    simp only at hf
    rw [hf]
  | never inTy s tag guard =>
    simp only [Goal.calls, List.append_eq_nil_iff] at h
    cases o <;> simp only [Goal.fails, givesTrue_calls_nil w w' _ h.2]
  | gather inTy s => cases o <;> simp only [Goal.fails]
  | ensures inTy s ens =>
    simp only [Goal.calls, List.append_eq_nil_iff] at h
    simp only [Goal.fails, givesTrue_calls_nil w w' _ h.2]

theorem Goal.source_calls_nil {g : Goal} (h : g.calls = []) : g.source.calls = [] := by
  cases g <;> simp only [Goal.calls, List.append_eq_nil_iff] at h <;> first | exact h.1 | exact h

/-- Theorem 0. A counterexample the search finds is one: the statement a proof would prove is false. The search
looks only at a goal that calls no provided interface, and evaluates in the world that answers nothing. -/
theorem refuted_not_holds {g : Goal} {i o : Value} (hc : g.calls = []) (hi : HasType i g.inTy)
    (ho : g.source.gives World.none i o) (h : g.fails World.none i o = some true) : ¬ g.Holds [] := by
  intro hh
  obtain ⟨w, hfit⟩ := World.fits_exists
  exact fails_refutes hi (Source.gives_calls_nil World.none w (Goal.source_calls_nil hc) ho)
    (Goal.fails_calls_nil World.none w i o hc ▸ h) (@hh w hfit (by simp))

/-- A goal that calls no provided interface assumes no contract. -/
theorem contractsOf_calls_nil (provided : List Provided) {g : Goal} (h : g.calls = []) : contractsOf provided g = [] := by
  simp [contractsOf, h]

/-- What `flow check` proves is what theorem 5 asks for: when each `guards` obligation holds as a proof proves it,
the guards are proved in every world that fits and keeps each contract the flows declare. -/
theorem guards_of_holds {wd : World} [wd.Fits] {flows : List Flow}
    (hk : ∀ f ∈ flows, ∀ d ∈ f.provided, ∀ c, d.contract? = some c → wd.Meets c)
    (h : ∀ f ∈ flows, ∀ c ∈ claims f, c.kind = "guards" → c.goal.Holds (contractsOf f.provided c.goal)) :
    GuardsProved wd flows :=
  guards_of_claims fun f hf c hc hkind => h f hf c hc hkind wd fun ct hct => by
    simp only [contractsOf, List.mem_filterMap] at hct
    obtain ⟨d, hd, hdc⟩ := hct
    split at hdc
    · exact hk f hf d hd ct hdc
    · simp at hdc

end Flow
