import Flow.Exec
import Flow.Theorems.Structure
/-!
Theorem 3: a flow that passes the checker comes to rest. Run with the fuel the checker works out, it never runs out
of fuel and never breaks. It ends, is handed off, waits at a gathering node, stops at an effect that gave no answer,
or stops where no single edge accepts an output, which is the one thing the structure can't rule out.
-/
namespace Flow

variable {wd : World}

/-- A rest that a checked flow may come to. An ending carries a value of the type the flow declares for that case.
`gaps` says whether the run may stop where no single edge accepts an output: the structure can't rule that out, and
the guards obligations can (`exec_no_gap`). -/
def Fine (gaps : Bool) (f : Flow) : Rest → Prop
  | .outOfFuel => False
  | .broken _ _ => False
  | .unansweredCall _ _ _ _ => False
  | .noEdge _ _ _ => gaps = true
  | .ended _ tag p => ∃ ty, (results f).find? tag = some ty ∧ HasType p ty
  | _ => True

/-- Every answer an effect node gives is one of its cases. -/
def WellTyped (flows : List Flow) (answers : Answers) : Prop :=
  ∀ f ∈ flows, ∀ name n input v, f.node? name = some n → answers f.name name input = some v →
    HasType v (.union n.out)

theorem fine_transfer {gaps : Bool} {f g : Flow} {r : Rest} (h : Fine gaps g r)
    (hne : ∀ nd tag p, r ≠ .ended nd tag p) : Fine gaps f r := by
  cases r <;> simp [Fine] at h ⊢ <;> first | exact h | exact absurd rfl (hne _ _ _)

theorem find_snoc_some : ∀ (fs : Fields) (n m : String) (t u : Ty),
    fs.find? n = some t → (fs.snoc m u).find? n = some t
  | .nil, _, _, _, _, h => by simp [Fields.find?] at h
  | .cons k v rest, n, m, t, u, h => by
    simp only [Fields.snoc, Fields.find?] at h ⊢
    split
    · rename_i hk; simpa [hk] using h
    · rename_i hk; simp only [hk, ite_false] at h; exact find_snoc_some rest n m t u h

theorem find_snoc_ne : ∀ (fs : Fields) (n m : String) (u : Ty), n ≠ m → (fs.snoc m u).find? n = fs.find? n
  | .nil, n, m, u, h => by simp [Fields.snoc, Fields.find?, Ne.symm h]
  | .cons k v rest, n, m, u, h => by
    simp only [Fields.snoc, Fields.find?]
    split
    · rfl
    · exact find_snoc_ne rest n m u h

theorem hasType_outW {n : Node} {v : Value} (h : HasType v (.union n.out)) : HasType v (.union n.outW) := by
  unfold Node.outW
  split
  · obtain ⟨tag, p, ct, rfl, hf, hp⟩ := union_inv h
    exact .tag (find_snoc_some _ _ _ _ _ hf) hp
  · exact h

theorem from_outW {n : Node} {tag : String} {p : Value} (h : HasType (.tag tag p) (.union n.outW))
    (hw : ¬ (n.gathers.isSome = true ∧ tag = "Wait")) : ∃ ct, n.out.find? tag = some ct ∧ HasType p ct := by
  unfold Node.outW at h
  split at h
  · rename_i hg
    have hne : tag ≠ "Wait" := fun ht => hw ⟨hg, ht⟩
    cases h with
    | tag hf hp => exact ⟨_, by rw [find_snoc_ne _ _ _ _ hne] at hf; exact hf, hp⟩
  · cases h with
    | tag hf hp => exact ⟨_, hf, hp⟩

theorem le_foldl_max : ∀ (l : List Nat) (init x : Nat), (x ≤ init ∨ x ∈ l) → x ≤ l.foldl max init
  | [], init, x, h => by
    rcases h with h | h
    · simpa using h
    · simp at h
  | y :: rest, init, x, h => by
    simp only [List.foldl_cons]
    apply le_foldl_max rest (max init y) x
    rcases h with h | h
    · exact .inl (Nat.le_trans h (Nat.le_max_left _ _))
    · simp only [List.mem_cons] at h
      rcases h with h | h
      · exact .inl (h ▸ Nat.le_max_right _ _)
      · exact .inr h

theorem lookup_mem : ∀ (l : List (String × Nat)) (k : String) (v : Nat), l.lookup k = some v → v ∈ l.map (·.2)
  | [], _, _, h => by simp at h
  | (k', v') :: rest, k, v, h => by
    simp only [List.lookup_cons] at h
    simp only [List.map_cons, List.mem_cons]
    split at h
    · simp at h; exact .inl h.symm
    · exact .inr (lookup_mem rest k v h)

theorem rank_le_max (f : Flow) (name : String) : rankOf f name ≤ maxRank f := by
  unfold rankOf rankIn maxRank
  cases h : (ranks f).lookup name with
  | none => simp
  | some v => exact le_foldl_max _ _ _ (.inr (lookup_mem _ _ _ h))

theorem cap_le_max {flows : List Flow} {g : Flow} (h : g ∈ flows) : cap g ≤ maxCap flows :=
  le_foldl_max _ _ _ (.inr (List.mem_map.mpr ⟨g, h, rfl⟩))

theorem spend_le (b : Budget) (k : String) : ∀ (es : List Edge),
    (es.map (fun e => spend b k e.name)).sum ≤ (es.map (fun e => b e.name)).sum
  | [] => by simp
  | e :: rest => by
    simp only [List.map_cons, List.sum_cons]
    have := spend_le b k rest
    have h1 : spend b k e.name ≤ b e.name := by unfold spend; split <;> omega
    omega

theorem spend_lt (b : Budget) : ∀ (es : List Edge) (e : Edge), e ∈ es → b e.name ≠ 0 →
    (es.map (fun x => spend b e.name x.name)).sum + 1 ≤ (es.map (fun x => b x.name)).sum
  | [], _, h, _ => by simp at h
  | x :: rest, e, h, hb => by
    simp only [List.map_cons, List.sum_cons]
    simp only [List.mem_cons] at h
    rcases h with h | h
    · subst h
      have h1 : spend b e.name e.name + 1 ≤ b e.name := by simp [spend]; omega
      have := spend_le b e.name rest
      omega
    · have := spend_lt b rest e h hb
      have h1 : spend b e.name x.name ≤ b x.name := by unfold spend; split <;> omega
      omega

theorem guard_holds [wd.Fits] {ctx : Ctx} {env : Env} {e : Edge} (h : guardOk ctx e.guard = true) (henv : EnvHasType env ctx) :
    ∃ b, guardHolds wd env e = some b := by
  unfold guardHolds
  unfold guardOk at h
  split at h
  · rename_i hg; simp [hg]
  · rename_i g hg
    obtain ⟨t, ht⟩ := isOk_ok h
    have htb : t = .bool := (sound_expr (wd := wd) _ _ _ _ ht).1 _ rfl
    subst htb
    obtain ⟨v, hv, hvt⟩ := eval_sound (wd := wd) ht henv
    obtain ⟨b, rfl⟩ := bool_inv hvt
    exact ⟨b, by simp [hg, hv]⟩

theorem pick_one {env : Env} {es : List Edge} {e : Edge} (h : pick wd env es = .one e) : e ∈ es := by
  unfold pick at h
  split at h
  · simp at h
  · split at h
    · rename_i e' hfilter
      simp at h
      subst h
      have : e' ∈ es.filter (fun e => guardHolds wd env e == some true) := by simp [hfilter]
      exact (List.mem_filter.mp this).1
    · simp at h

theorem pick_not_stuck {env : Env} {es : List Edge} (h : ∀ e ∈ es, ∃ b, guardHolds wd env e = some b) (en : String) :
    pick wd env es ≠ .stuck en := by
  unfold pick
  split
  · rename_i e hfind
    have hm := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    obtain ⟨b, hb⟩ := h e hm
    simp [hb] at hp
  · split <;> simp

theorem places_fine {gaps : Bool} {run : Value → Option Run} {et : Ty} {g : Flow}
    (hrun : ∀ it, HasType it et → ∃ r, run it = some r ∧ Fine gaps g r.rest) :
    ∀ (elems : Values), AllHave elems et →
      match places run elems with
      | .filled ps _ => AllHave ps (Ty.opt (.union (results g)))
      | .stop r => (∃ nd o m, r.rest = .noEdge nd o m) ∧ gaps = true
  | .nil, _ => by simp [places]; exact .nil
  | .cons it rest, h => by
    cases h with
    | cons hit hrest =>
      obtain ⟨r, hr, hfine⟩ := hrun it hit
      have ih := places_fine hrun rest hrest
      simp only [places, hr]
      have hnone : HasType Value.none (Ty.opt (.union (results g))) :=
        .tag (ct := Ty.unit) (by simp [Fields.find?]) (.record .nil)
      cases hrest' : r.rest with
      | outOfFuel => simp [hrest', Fine] at hfine
      | broken a b => simp [hrest', Fine] at hfine
      | unansweredCall a b c d => simp [hrest', Fine] at hfine
      | noEdge a b c => exact ⟨⟨a, b, c, hrest'⟩, by simpa [hrest', Fine] using hfine⟩
      | ended nd tag p =>
        simp only [hrest', Fine] at hfine
        obtain ⟨ty, hty, hp⟩ := hfine
        simp only
        cases hpl : places run rest with
        | filled ps vs =>
          simp only [hpl] at ih ⊢
          exact .cons (.tag (ct := .union (results g)) (by simp [Fields.find?]) (.tag hty hp)) ih
        | stop r' =>
          simp only [hpl] at ih ⊢
          exact ih
      | handedOff a b =>
        simp only
        cases hpl : places run rest with
        | filled ps vs => simp only [hpl] at ih ⊢; exact .cons hnone ih
        | stop r' => simp only [hpl] at ih ⊢; exact ih
      | waiting a =>
        simp only
        cases hpl : places run rest with
        | filled ps vs => simp only [hpl] at ih ⊢; exact .cons hnone ih
        | stop r' => simp only [hpl] at ih ⊢; exact ih
      | unanswered a b =>
        simp only
        cases hpl : places run rest with
        | filled ps vs => simp only [hpl] at ih ⊢; exact .cons hnone ih
        | stop r' => simp only [hpl] at ih ⊢; exact ih

/-- What the proofs ask of a run of another flow: started well, it rests well. -/
abbrev SubFine (gaps : Bool) (flows : List Flow) (f : Flow) (sub : Flow → Value → Run) : Prop :=
  ∀ g s v, g ∈ flows → flowRankOf flows g.name < flowRankOf flows f.name → g.node? g.start = some s →
    HasType v s.inTy → Fine gaps g (sub g v).rest

theorem produce_fine [wd.Fits] {gaps : Bool} {flows : List Flow} {answers : Answers} {sub : Flow → Value → Run} {f : Flow}
    {n : Node} {name : String} {input : Value} (hc : Checked flows) (hw : WellTyped flows answers) (hf : f ∈ flows)
    (hn : f.node? name = some n) (hi : HasType input n.inTy) (hsub : SubFine gaps flows f sub) :
    match produce wd flows answers sub f n name input with
    | .stop r => Fine gaps f r.rest
    | .out v _ => HasType v (.union n.outW) := by
  have hok := node_ok hc hf hn
  have answered : n.kind ≠ .function → n.kind ≠ .flow →
      match produce wd flows answers sub f n name input with
      | .stop r => Fine gaps f r.rest
      | .out v _ => HasType v (.union n.outW) := by
    intro h1 h2
    have hprod : produce wd flows answers sub f n name input =
        match answers f.name name input with
        | some v => .out v []
        | none => .stop ⟨[], .unanswered name input⟩ := by
      unfold produce
      cases hk : n.kind <;> simp_all <;> (cases answers f.name name input <;> rfl)
    rw [hprod]
    cases hv : answers f.name name input with
    | none => simp [Fine]
    | some v => exact hasType_outW (hw f hf name n input v hn hv)
  cases hk : n.kind with
  | function =>
    obtain ⟨tr, t, htr, ht⟩ := node_function hok hk
    have htt : t = .union n.outW := (sound_expr (wd := wd) _ _ _ _ ht).1 _ rfl
    subst htt
    have henv : EnvHasType [("in", input)] (nodeCtx n) := env_extend (fun _ _ h => by simp at h) hi
    obtain ⟨v, hv, hvt⟩ := eval_sound (wd := wd) ht henv
    simp only [produce, hk, htr, hv]
    exact hvt
  | flow =>
    obtain ⟨gname, g, s, hs, hg, hstart, hin, hrank, hall⟩ := node_flow hok hk
    have hfine := hsub g s input (findFlow_mem hg).1 hrank hstart (hin ▸ hi)
    simp only [produce, hk, hs, Option.bind, hg]
    cases hrest : (sub g input).rest with
    | ended nd tag p =>
      simp only [hrest, Fine] at hfine
      obtain ⟨ty, hty, hp⟩ := hfine
      exact hasType_outW (.tag (hall tag ty hty) hp)
    | outOfFuel => simp [hrest, Fine] at hfine
    | broken a b => simp [hrest, Fine] at hfine
    | unansweredCall a b c d => simp [hrest, Fine] at hfine
    | handedOff a b => simp [hrest, Fine]
    | waiting a => simp [hrest, Fine]
    | unanswered a b => simp [hrest, Fine]
    | noEdge a b c => simpa [hrest, Fine] using hfine
  | relation => exact answered (by simp [hk]) (by simp [hk])
  | effect => exact answered (by simp [hk]) (by simp [hk])
  | handoff => exact answered (by simp [hk]) (by simp [hk])

/-- `places_fine`, said as two implications. -/
theorem places_cases {gaps : Bool} {run : Value → Option Run} {et : Ty} {g : Flow}
    (hrun : ∀ it, HasType it et → ∃ r, run it = some r ∧ Fine gaps g r.rest) (elems : Values) (h : AllHave elems et) :
    (∀ r, places run elems = .stop r → (∃ nd o m, r.rest = .noEdge nd o m) ∧ gaps = true) ∧
    (∀ ps vs, places run elems = .filled ps vs → AllHave ps (Ty.opt (.union (results g)))) := by
  have := places_fine hrun elems h
  constructor
  · intro r hr; simp only [hr] at this; exact this
  · intro ps vs hr; simp only [hr] at this; exact this

theorem follow_fine [wd.Fits] {gaps : Bool} {flows : List Flow} {sub : Flow → Value → Run}
    {cont : String → Value → Budget → Run}
    {f : Flow} {n : Node} {name : String} {input : Value} {budget : Budget} {v : Value} {inner : List Visit}
    (hc : Checked flows) (hf : f ∈ flows) (hn : f.node? name = some n) (hi : HasType input n.inTy)
    (hv : HasType v (.union n.outW)) (hsub : SubFine gaps flows f sub)
    (hgap : gaps = false → ∀ tag payload ct matching, v = .tag tag payload → n.out.find? tag = some ct →
      HasType payload ct → ¬ n.ends.contains tag = true →
      pick wd [("out", payload), ("in", input)] (f.edges.filter (fun e => e.src == name && e.onCase == tag))
        ≠ .notOne matching)
    (hcont : ∀ dst d w b', f.node? dst = some d → HasType w d.inTy →
      budgetSum f b' * (maxRank f + 1) + rankOf f dst < budgetSum f budget * (maxRank f + 1) + rankOf f name →
      Fine gaps f (cont dst w b').rest) :
    Fine gaps f (follow wd flows sub cont f n name input budget v inner).rest := by
  have hok := node_ok hc hf hn
  obtain ⟨tag, payload, ct0, rfl, _, _⟩ := union_inv hv
  unfold follow
  simp only
  split
  · simp [Fine]
  · rename_i hwait
    obtain ⟨ct, hct, hp⟩ := from_outW hv (by simpa using hwait)
    split
    · rename_i hends
      obtain ⟨ct', hct', hres⟩ := node_ends hok hends
      have : ct' = ct := by simpa [hct] using hct'.symm
      subst this
      exact ⟨ct', hres, hp⟩
    · rename_i hnotend
      have henv := edge_env (n := n) hp hi
      -- What holds of every edge that leaves this node on this case.
      have hedge : ∀ e ∈ f.edges.filter (fun e => e.src == name && e.onCase == tag),
          e ∈ f.edges ∧ e.src = name ∧ f.node? e.src = some n ∧ n.out.find? e.onCase = some ct := by
        intro e he
        obtain ⟨hmem, hcond⟩ := List.mem_filter.mp he
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact ⟨hmem, hcond.1, hcond.1 ▸ hn, hcond.2 ▸ hct⟩
      split
      · rename_i en hpick
        exfalso
        refine pick_not_stuck (fun e he => ?_) en hpick
        obtain ⟨hmem, _, hsrc, hcase⟩ := hedge e he
        obtain ⟨n', ct', hn', hct', hg⟩ := edge_src (edge_ok hc hf hmem)
        have hnn : n' = n := by simpa [hsrc] using hn'.symm
        subst hnn
        have hcc : ct' = ct := by simpa [hcase] using hct'.symm
        subst hcc
        exact guard_holds hg henv
      · rename_i matching hpick
        simp only [Fine]
        cases hgaps : gaps with
        | true => rfl
        | false => exact absurd hpick (hgap hgaps tag payload ct matching rfl hct hp hnotend)
      · rename_i e hpick
        obtain ⟨hmem, hname, hsrc, hcase⟩ := hedge e (pick_one hpick)
        have heok := edge_ok hc hf hmem
        split
        · rename_i hnone
          obtain ⟨d, t, hd, ht, halt⟩ := edge_plain heok hnone hsrc hcase
          have htd : t = d.inTy := (sound_expr (wd := wd) _ _ _ _ ht).1 _ rfl
          subst htd
          obtain ⟨w, hw, hwt⟩ := eval_sound (wd := wd) ht henv
          simp only [hw]
          rcases halt with ⟨hb, hr⟩ | ⟨b, o, on, hb, ho, hon, hin, hr⟩
          · simp only [hb]
            exact hcont e.dst d w budget hd hwt (by rw [hname] at hr; omega)
          · simp only [hb, ho]
            split
            · exact hcont o on w budget hon (hin ▸ hwt) (by rw [hname] at hr; omega)
            · rename_i hleft
              refine hcont e.dst d w (spend budget e.name) hd hwt ?_
              have h1 := spend_lt budget f.edges e hmem hleft
              have h2 := rank_le_max f e.dst
              have h3 := Nat.mul_le_mul_right (maxRank f + 1) h1
              rw [Nat.add_mul] at h3
              unfold budgetSum
              omega
        · rename_i ex hsome
          obtain ⟨d, et, gname, g, s, t, hd, hty, hvia, hg, hstart, hrank, hbt, hin, hr⟩ :=
            edge_each heok hsome hsrc hcase
          obtain ⟨lv, hlv, hlvt⟩ := eval_sound (wd := wd) hty henv
          obtain ⟨elems, rfl, helems⟩ := list_inv hlvt
          have hts : t = s.inTy := (sound_expr (wd := wd) _ _ _ _ hbt).1 _ rfl
          subst hts
          simp only [hlv, hvia, Option.bind, hg]
          have hpl := places_cases (g := g) (et := et)
            (run := fun it =>
              match eval wd [("it", it), ("out", payload), ("in", input)] e.bind with
              | some w => some (sub g w)
              | none =>
                (firstUnanswered wd [("it", it), ("out", payload), ("in", input)] e.bind).map
                  (fun (interface, params, arguments) => ⟨[], .unansweredCall name interface params arguments⟩))
            (fun it hit => by
              obtain ⟨w, hw, hwt⟩ := eval_sound (wd := wd) hbt (env_extend henv hit)
              exact ⟨sub g w, by simp [hw], hsub g s w (findFlow_mem hg).1 hrank hstart hwt⟩)
            elems helems
          split
          · rename_i r hplaces
            obtain ⟨⟨nd, o, m, hrest⟩, hgaps⟩ := hpl.1 r hplaces
            simp [hrest, Fine, hgaps]
          · rename_i ps vs hplaces
            refine hcont e.dst d (gatherInput payload ps) budget hd ?_ (by rw [hname] at hr; omega)
            rw [hin]
            exact .record (.cons hp (.cons (.list (hpl.2 ps vs hplaces)) .nil))

/-- What rules a gap out: whenever a node gives an output of a case that isn't an ending, exactly one edge accepts
it. `Flow.Theorems.Guards` shows this from the guards obligations. -/
abbrev NoGap (wd : World) (flows : List Flow) (answers : Answers) : Prop :=
  ∀ f ∈ flows, ∀ (sub : Flow → Value → Run) name n input tag payload inner ct matching,
    f.node? name = some n → HasType input n.inTy →
    produce wd flows answers sub f n name input = .out (.tag tag payload) inner →
    n.out.find? tag = some ct → HasType payload ct → ¬ n.ends.contains tag = true →
    pick wd [("out", payload), ("in", input)] (f.edges.filter (fun e => e.src == name && e.onCase == tag))
      ≠ .notOne matching

/-- A run from any node of a checked flow, given enough fuel, rests well. -/
theorem runNode_fine [wd.Fits] {gaps : Bool} {flows : List Flow} {answers : Answers} (hc : Checked flows)
    (hw : WellTyped flows answers) (hgap : gaps = false → NoGap wd flows answers) :
    ∀ (fuel : Nat) (f : Flow) (name : String) (n : Node) (input : Value) (budget : Budget),
      f ∈ flows → f.node? name = some n → HasType input n.inTy →
      flowRankOf flows f.name * maxCap flows + budgetSum f budget * (maxRank f + 1) + rankOf f name + 1 ≤ fuel →
      Fine gaps f (runNode wd flows answers fuel f name input budget).rest
  | 0, _, _, _, _, _, _, _, _, hfuel => by omega
  | k + 1, f, name, n, input, budget, hf, hn, hi, hfuel => by
    have hsub : SubFine gaps flows f (fun g v => runNode wd flows answers k g g.start v (fullBudget g)) := by
      intro g s v hg hrank hstart hv
      refine runNode_fine hc hw hgap k g g.start s v (fullBudget g) hg hstart hv ?_
      have h1 := Nat.mul_le_mul_right (maxCap flows) (Nat.succ_le_of_lt hrank)
      rw [Nat.succ_mul] at h1
      have h2 := cap_le_max hg
      have h3 := rank_le_max g g.start
      unfold cap at h2
      omega
    unfold runNode
    simp only [hn]
    split
    · simp [Fine]
    · have hp := produce_fine (wd := wd) (sub := fun g v => runNode wd flows answers k g g.start v (fullBudget g))
        hc hw hf hn hi hsub
      split
      · rename_i r hprod
        simp only [hprod] at hp
        exact hp
      · rename_i v inner hprod
        simp only [hprod] at hp
        exact follow_fine hc hf hn hi hp hsub
          (fun hg tag payload ct matching hv hct hpt hne =>
            hgap hg f hf _ name n input tag payload inner ct matching hn hi (hv ▸ hprod) hct hpt hne)
          (fun dst d w b' hd hwt hlt =>
            runNode_fine hc hw hgap k f dst d w b' hf hd hwt (by omega))

/-- A checked flow, run from its start with the fuel the checker works out, rests well. -/
theorem exec_fine [wd.Fits] {gaps : Bool} {flows : List Flow} {answers : Answers} {f : Flow} {s : Node} {input : Value}
    (hc : Checked flows) (hw : WellTyped flows answers) (hgap : gaps = false → NoGap wd flows answers) (hf : f ∈ flows)
    (hs : f.node? f.start = some s) (hi : HasType input s.inTy) :
    Fine gaps f (exec wd flows f answers input (fuel flows f)).rest := by
  unfold exec
  refine runNode_fine hc hw hgap _ f f.start s input (fullBudget f) hf hs hi ?_
  have := rank_le_max f f.start
  unfold fuel cap
  omega

/-- Theorem 3. In a world that fits, a flow that passes the checker, run from its start with the fuel the checker
works out, on an input of its type and with answers of the right types, comes to rest: it never runs out of fuel,
never breaks, and never lacks an answer from a provided interface. -/
theorem exec_rests [wd.Fits] {flows : List Flow} {answers : Answers} {f : Flow} {s : Node} {input : Value}
    (hc : Checked flows) (hw : WellTyped flows answers) (hf : f ∈ flows) (hs : f.node? f.start = some s)
    (hi : HasType input s.inTy) :
    (exec wd flows f answers input (fuel flows f)).rest ≠ .outOfFuel ∧
      (∀ node why, (exec wd flows f answers input (fuel flows f)).rest ≠ .broken node why) ∧
      ∀ node interface params arguments,
        (exec wd flows f answers input (fuel flows f)).rest ≠ .unansweredCall node interface params arguments := by
  have h := exec_fine (wd := wd) (gaps := true) hc hw (fun h => by simp at h) hf hs hi
  refine ⟨?_, ?_, ?_⟩
  · intro heq; simp [heq, Fine] at h
  · intro node why heq; simp [heq, Fine] at h
  · intro node interface params arguments heq; simp [heq, Fine] at h

/-- A checked flow has a start node, so `exec_rests` applies to every flow in a checked file. -/
theorem checked_start {flows : List Flow} (hc : Checked flows) {f : Flow} (hf : f ∈ flows) :
    ∃ s, f.node? f.start = some s := by
  have := (checked_parts (hc f hf)).1
  unfold flowOk at this
  exact Option.isSome_iff_exists.mp this

end Flow
