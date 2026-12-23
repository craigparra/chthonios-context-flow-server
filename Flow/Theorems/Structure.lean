import Flow.Structure
import Flow.Theorems.Soundness
/-!
Theorem 2: in a flow that passes the checker, every case goes somewhere, and every bind gives a value the next node
takes. This file also turns "the checker found no faults" into the facts the other theorems use.
-/
namespace Flow

variable {wd : World}

/-- Every flow in the file passes the structural checker. -/
def Checked (flows : List Flow) : Prop := ∀ f ∈ flows, faultsOf flows f = []

theorem rankIn_ranks (f : Flow) (name : String) : rankIn (ranks f) name = rankOf f name := rfl

theorem isOk_ok {ε α : Type} {r : Except ε α} (h : isOk r = true) : ∃ t, r = .ok t := by
  cases r with
  | ok t => exact ⟨t, rfl⟩
  | error e => simp [isOk] at h

theorem node?_mem {f : Flow} {name : String} {n : Node} (h : f.node? name = some n) :
    n ∈ f.nodes ∧ n.name = name := by
  unfold Flow.node? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem findFlow_mem {flows : List Flow} {name : String} {g : Flow} (h : findFlow flows name = some g) :
    g ∈ flows ∧ g.name = name := by
  unfold findFlow at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem checked_parts {flows : List Flow} {f : Flow} (h : faultsOf flows f = []) :
    flowOk f = true ∧ (∀ n ∈ f.nodes, nodeOk flows f n = true) ∧ ∀ e ∈ f.edges, edgeOk flows f e = true := by
  simp only [faultsOf, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨⟨hf, hn⟩, he⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp only [flowFaults] at hf
    split at hf
    · simp at hf
    · rename_i hc
      simp [hf] at hc
      exact hc
  · intro n hmem
    have := hn n hmem
    simp only [nodeFaults] at this
    split at this
    · simp at this
    · rename_i hc
      simp [this] at hc
      exact hc
  · intro e hmem
    have := he e hmem
    simp only [edgeFaultsWith] at this
    split at this
    · simp at this
    · rename_i hc
      simp [this] at hc
      exact hc

theorem node_ok {flows : List Flow} (hc : Checked flows) {f : Flow} (hf : f ∈ flows) {name : String} {n : Node}
    (hn : f.node? name = some n) : nodeOk flows f n = true :=
  (checked_parts (hc f hf)).2.1 n (node?_mem hn).1

theorem edge_ok {flows : List Flow} (hc : Checked flows) {f : Flow} (hf : f ∈ flows) {e : Edge}
    (he : e ∈ f.edges) : edgeOk flows f e = true :=
  (checked_parts (hc f hf)).2.2 e he

theorem find_toList : ∀ (fs : Fields) (n : String) (t : Ty), fs.find? n = some t → (n, t) ∈ fs.toList
  | .nil, _, _, h => by simp [Fields.find?] at h
  | .cons m u rest, n, t, h => by
    simp only [Fields.find?] at h
    simp only [Fields.toList, List.mem_cons]
    split at h
    · rename_i hm
      simp at h
      exact .inl (by simp [hm, h])
    · exact .inr (find_toList rest n t h)

theorem node_wait {flows : List Flow} {f : Flow} {n : Node} (h : nodeOk flows f n = true) :
    n.out.find? "Wait" = none := by
  simp only [nodeOk, Bool.and_eq_true] at h
  simpa using h.1.1.1

theorem node_ends {flows : List Flow} {f : Flow} {n : Node} (h : nodeOk flows f n = true) {tag : String}
    (ht : n.ends.contains tag = true) : ∃ ct, n.out.find? tag = some ct ∧ (results f).find? tag = some ct := by
  simp only [nodeOk, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.1.1.2 tag (by simpa using ht)
  simp only [Bool.and_eq_true] at this
  obtain ⟨hs, he⟩ := this
  obtain ⟨ct, hct⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨ct, hct, (by simpa [hct] using he : some ct = (results f).find? tag).symm⟩

/-- Theorem 2, first part: a case that doesn't end the run has an edge. -/
theorem checked_cases {flows : List Flow} (hc : Checked flows) {f : Flow} (hf : f ∈ flows) {n : Node}
    (hn : n ∈ f.nodes) {tag : String} {ct : Ty} (ht : n.out.find? tag = some ct) :
    tag ∈ n.ends ∨ ∃ e ∈ f.edges, e.src = n.name ∧ e.onCase = tag := by
  have h := (checked_parts (hc f hf)).2.1 n hn
  simp only [nodeOk, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.1.2 tag (find_names n.out tag ct ht)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  rcases this with h1 | ⟨e, he, hs, ho⟩
  · exact .inl (by simpa using h1)
  · exact .inr ⟨e, he, hs, ho⟩

theorem node_function {flows : List Flow} {f : Flow} {n : Node} (h : nodeOk flows f n = true)
    (hk : n.kind = .function) :
    ∃ tr t, n.transform = some tr ∧ typeOf (nodeCtx n) (some (.union n.outW)) tr = .ok t := by
  simp only [nodeOk, Bool.and_eq_true, hk] at h
  have h2 := h.2
  split at h2
  · rename_i tr htr
    obtain ⟨t, ht⟩ := isOk_ok h2
    exact ⟨tr, t, htr, ht⟩
  · simp at h2

theorem node_flow {flows : List Flow} {f : Flow} {n : Node} (h : nodeOk flows f n = true)
    (hk : n.kind = .flow) :
    ∃ gname g s, n.sub = some gname ∧ findFlow flows gname = some g ∧ g.node? g.start = some s ∧
      s.inTy = n.inTy ∧ flowRankOf flows g.name < flowRankOf flows f.name ∧
      ∀ tag ty, (results g).find? tag = some ty → n.out.find? tag = some ty := by
  simp only [nodeOk, Bool.and_eq_true, hk] at h
  have h2 := h.2
  split at h2
  · rename_i gname hsub
    split at h2
    · rename_i g hg
      split at h2
      · rename_i s hs
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        obtain ⟨⟨hin, hrank⟩, hall⟩ := h2
        refine ⟨gname, g, s, hsub, hg, hs, hin, hrank, fun tag ty hfind => ?_⟩
        have := List.all_eq_true.mp hall (tag, ty) (find_toList _ _ _ hfind)
        simpa using this
      · simp at h2
    · simp at h2
  · simp at h2

theorem edge_src {flows : List Flow} {f : Flow} {e : Edge} (h : edgeOk flows f e = true) :
    ∃ n ct, f.node? e.src = some n ∧ n.out.find? e.onCase = some ct ∧ guardOk (edgeCtx n ct) e.guard = true := by
  unfold edgeOk edgeOkWith at h
  split at h
  · simp at h
  · rename_i n hn
    split at h
    · simp at h
    · rename_i ct hct
      simp only [Bool.and_eq_true] at h
      exact ⟨n, ct, hn, hct, h.1⟩

theorem edge_plain {flows : List Flow} {f : Flow} {e : Edge} (h : edgeOk flows f e = true)
    (hnone : e.each = none) {n : Node} {ct : Ty} (hn : f.node? e.src = some n) (hct : n.out.find? e.onCase = some ct) :
    ∃ d t, f.node? e.dst = some d ∧ typeOf (edgeCtx n ct) (some d.inTy) e.bind = .ok t ∧
      ((e.bound = none ∧ rankOf f e.dst < rankOf f e.src) ∨
       (∃ b o on, e.bound = some b ∧ e.otherwise = some o ∧ f.node? o = some on ∧ on.inTy = d.inTy ∧
          rankOf f o < rankOf f e.src)) := by
  unfold edgeOk edgeOkWith at h
  simp only [hn, hct, hnone, Bool.and_eq_true, rankIn_ranks] at h
  obtain ⟨_, h⟩ := h
  split at h
  · simp at h
  · rename_i d hd
    simp only [Bool.and_eq_true] at h
    obtain ⟨hb, h⟩ := h
    obtain ⟨t, ht⟩ := isOk_ok hb
    refine ⟨d, t, hd, ht, ?_⟩
    split at h
    · rename_i hb ho
      exact .inl ⟨hb, of_decide_eq_true h⟩
    · rename_i b o hb ho
      split at h
      · rename_i on hon
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact .inr ⟨b, o, on, hb, ho, hon, h.1, of_decide_eq_true h.2⟩
      · simp at h
    · simp at h

theorem edge_each {flows : List Flow} {f : Flow} {e : Edge} (h : edgeOk flows f e = true)
    {ex : Expr} (hsome : e.each = some ex) {n : Node} {ct : Ty} (hn : f.node? e.src = some n)
    (hct : n.out.find? e.onCase = some ct) :
    ∃ d et gname g s t, f.node? e.dst = some d ∧ typeOf (edgeCtx n ct) none ex = .ok (.list et) ∧
      e.via = some gname ∧ findFlow flows gname = some g ∧ g.node? g.start = some s ∧
      flowRankOf flows g.name < flowRankOf flows f.name ∧
      typeOf (("it", et) :: edgeCtx n ct) (some s.inTy) e.bind = .ok t ∧
      d.inTy = gatherIn ct (results g) ∧ rankOf f e.dst < rankOf f e.src := by
  unfold edgeOk edgeOkWith at h
  simp only [hn, hct, hsome, Bool.and_eq_true, rankIn_ranks] at h
  obtain ⟨_, h⟩ := h
  split at h
  · simp at h
  · rename_i d hd
    split at h
    · rename_i et gname hty hvia
      split at h
      · rename_i g hg
        split at h
        · rename_i s hs
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨_, hrank⟩, hb⟩, hin⟩, hr⟩ := h
          obtain ⟨t, ht⟩ := isOk_ok hb
          exact ⟨d, et, gname, g, s, t, hd, hty, hvia, hg, hs, hrank, ht, hin, of_decide_eq_true hr⟩
        · simp at h
      · simp at h
    · simp at h

/-- The two names an edge's expressions see have values of their types. -/
theorem edge_env {n : Node} {ct : Ty} {payload input : Value} (hp : HasType payload ct) (hi : HasType input n.inTy) :
    EnvHasType [("out", payload), ("in", input)] (edgeCtx n ct) :=
  env_extend (env_extend (fun _ _ h => by simp at h) hi) hp

/-- Theorem 2, second part: on a plain edge, `bind` gives a value that the next node takes. -/
theorem checked_bind [wd.Fits] {flows : List Flow} (hc : Checked flows) {f : Flow} (hf : f ∈ flows) {e : Edge}
    (he : e ∈ f.edges) (hnone : e.each = none) {n : Node} {ct : Ty} (hn : f.node? e.src = some n)
    (hct : n.out.find? e.onCase = some ct) {payload input : Value} (hp : HasType payload ct)
    (hi : HasType input n.inTy) :
    ∃ d w, f.node? e.dst = some d ∧ eval wd [("out", payload), ("in", input)] e.bind = some w ∧ HasType w d.inTy := by
  obtain ⟨d, t, hd, ht, _⟩ := edge_plain (edge_ok hc hf he) hnone hn hct
  have htd : t = d.inTy := (sound_expr (wd := wd) _ _ _ _ ht).1 _ rfl
  subst htd
  obtain ⟨w, hw, hwt⟩ := eval_sound (wd := wd) ht (edge_env hp hi)
  exact ⟨d, w, hd, hw, hwt⟩

end Flow
