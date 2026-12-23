import Flow.Typing
import Flow.Eval
import Flow.Theorems.Keys
/-! A call that passes the type checker has a value of its type: what theorem 1 needs of the operations. -/
namespace Flow

theorem textsOf_of : ∀ {vs : Values}, AllHave vs .text → ∃ l, textsOf vs = some l
  | .nil, _ => ⟨[], rfl⟩
  | .cons v rest, h => by
    cases h with
    | cons hv hrest =>
      cases hv
      obtain ⟨l, hl⟩ := textsOf_of hrest
      simp [textsOf, hl]

theorem intsOf_of : ∀ {vs : Values}, AllHave vs .int → ∃ l, intsOf vs = some l
  | .nil, _ => ⟨[], rfl⟩
  | .cons v rest, h => by
    cases h with
    | cons hv hrest =>
      cases hv
      obtain ⟨l, hl⟩ := intsOf_of hrest
      simp [intsOf, hl]

theorem texts_have : ∀ (l : List String), AllHave (Values.ofList (l.map .text)) .text
  | [] => .nil
  | _ :: rest => .cons .text (texts_have rest)

theorem ints_have : ∀ (l : List Int), AllHave (Values.ofList (l.map .int)) .int
  | [] => .nil
  | _ :: rest => .cons .int (ints_have rest)

theorem none_has (t : Ty) : HasType Value.none (Ty.opt t) :=
  .tag (ct := Ty.unit) (by simp [Fields.find?]) (.record .nil)

theorem some_has {v : Value} {t : Ty} (h : HasType v t) : HasType (Value.some v) (Ty.opt t) :=
  .tag (ct := t) (by simp [Fields.find?]) h

/-- A value of an optional type is `none`, or `some` of a value of the payload's type. -/
theorem opt_inv : ∀ {v : Value} {t : Ty}, HasType v (Ty.opt t) →
    ∃ n p, v = .tag n p ∧ (n = "none" ∨ (n ≠ "none" ∧ HasType p t))
  | .tag n p, t, h => by
    cases h with
    | tag hf hp =>
      refine ⟨n, p, rfl, ?_⟩
      by_cases hn : n = "none"
      · exact .inl hn
      · refine .inr ⟨hn, ?_⟩
        simp only [Fields.find?] at hf
        have hn' : ¬ "none" = n := fun h => hn h.symm
        simp only [hn', ite_false] at hf
        split at hf
        · simp at hf; subst hf; exact hp
        · simp at hf
  | .bool _, _, h | .int _, _, h | .text _, _, h | .opaque _, _, h | .list _, _, h | .record _, _, h
  | .decimal _ _, _, h | .float _ _, _, h | .bytes _, _, h => by cases h

/-- Each argument has its type. -/
inductive ArgsHave : List Value → List Ty → Prop where
  | nil : ArgsHave [] []
  | cons : HasType v t → ArgsHave vs ts → ArgsHave (v :: vs) (t :: ts)

theorem ArgsHave.none {vs : List Value} (h : ArgsHave vs []) : vs = [] := by cases h; rfl

theorem ArgsHave.one {vs : List Value} {x : Ty} (h : ArgsHave vs [x]) : ∃ a, vs = [a] ∧ HasType a x := by
  cases h with
  | cons ha rest => cases rest; exact ⟨_, rfl, ha⟩

theorem ArgsHave.two {vs : List Value} {x y : Ty} (h : ArgsHave vs [x, y]) :
    ∃ a b, vs = [a, b] ∧ HasType a x ∧ HasType b y := by
  cases h with
  | cons ha rest => obtain ⟨b, rfl, hb⟩ := rest.one; exact ⟨_, b, rfl, ha, hb⟩

theorem ArgsHave.three {vs : List Value} {x y z : Ty} (h : ArgsHave vs [x, y, z]) :
    ∃ a b c, vs = [a, b, c] ∧ HasType a x ∧ HasType b y ∧ HasType c z := by
  cases h with
  | cons ha rest => obtain ⟨b, c, rfl, hb, hc⟩ := rest.two; exact ⟨_, b, c, rfl, ha, hb, hc⟩

theorem entryOf_eq {et k v : Ty} (h : et.entryOf? = some (k, v)) : et = Ty.entry k v := by
  unfold Ty.entryOf? at h
  split at h
  · split at h
    · rename_i hn
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := hn
      rfl
    · simp at h
  · simp at h

theorem entry_has {kv vv : Value} {k v : Ty} (hk : HasType kv k) (hv : HasType vv v) :
    HasType (Value.entry kv vv) (Ty.entry k v) := .record (.cons hk (.cons hv .nil))

theorem entry_inv {e : Value} {k v : Ty} (h : HasType e (Ty.entry k v)) :
    ∃ kv vv, e = Value.entry kv vv ∧ HasType kv k ∧ HasType vv v := by
  cases h with
  | record hf =>
    cases hf with
    | cons hk hr =>
      cases hr with
      | cons hv hn => cases hn; exact ⟨_, _, rfl, hk, hv⟩

theorem entryKey_has {e : Value} {k v : Ty} (h : HasType e (Ty.entry k v)) : HasType (entryKey e) k := by
  obtain ⟨kv, vv, rfl, hk, _⟩ := entry_inv h
  exact hk

theorem entryValue_has {e : Value} {k v : Ty} (h : HasType e (Ty.entry k v)) : HasType (entryValue e) v := by
  obtain ⟨kv, vv, rfl, _, hv⟩ := entry_inv h
  exact hv

theorem optOf_eq {x t : Ty} (h : x.optOf? = some t) : x = Ty.opt t := by
  unfold Ty.optOf? at h
  split at h
  · simp at h; subst h; rfl
  · simp at h

/-- A value the type holds can be read as the type's Lean form. -/
theorem Scalar.read_of_holds {s : Scalar} {v : Value} (h : s.holds v = true) : ∃ x, s.read v = some x := by
  cases s <;> cases v <;> simp [Scalar.holds, Scalar.bounds?, Scalar.range?] at h <;> exact ⟨_, rfl⟩

theorem Scalar.fallback_holds (s : Scalar) : s.holds s.fallback = true := by
  cases s <;> decide

/-- What `put` gives is a value of the type, whatever it was given. -/
theorem Scalar.put_holds (s : Scalar) (x : s.Rep) : s.holds (s.put x) = true := by
  unfold Scalar.put
  split
  · assumption
  · exact s.fallback_holds

/-- A type `to_text` takes is a number, a decimal or text. -/
theorem Scalar.texted_shape {s : Scalar} {v : Value} (hs : s.texted = true) (h : s.holds v = true) :
    (∃ i, v = .int i) ∨ (∃ u n, v = .decimal u n) ∨ (∃ t, v = .text t) := by
  cases s <;> cases v <;> simp [Scalar.texted, Scalar.sized, Scalar.holds, Scalar.bounds?, Scalar.range?] at hs h <;>
    simp

theorem Scalar.bytes_inv {v : Value} (h : Scalar.holds .bytes v = true) : ∃ bs, v = .bytes bs ∧ ∀ b ∈ bs, b < 256 := by
  cases v <;> simp [Scalar.holds, Scalar.bounds?, Scalar.range?] at h
  exact ⟨_, rfl, h⟩

theorem Scalar.bytes_of {bs : List Nat} (h : ∀ b ∈ bs, b < 256) : Scalar.holds .bytes (.bytes bs) = true := by
  simpa [Scalar.holds] using h

/-- A sized integer is a number. -/
theorem Scalar.sized_int {s : Scalar} {v : Value} (hs : s.sized = true) (h : s.holds v = true) : ∃ i, v = .int i := by
  cases s <;> cases v <;> simp [Scalar.sized, Scalar.holds, Scalar.bounds?, Scalar.range?] at hs h <;> exact ⟨_, rfl⟩

theorem Rounding.ofName_name (m : Rounding) : Rounding.ofName? m.name = some m := by
  cases m <;> rfl

/-- A case of `Rounding` is one of the six. -/
theorem Rounding.get_of : ∀ {v : Value}, HasType v Ty.rounding → ∃ n p m, v = .tag n p ∧ Rounding.ofName? n = some m
  | .tag n p, h => by
    refine ⟨n, p, ?_⟩
    cases h with
    | tag hf hp =>
      simp only [Ty.rounding, Fields.find?] at hf
      repeat' split at hf
      all_goals first
        | (rename_i hn; subst hn; exact ⟨_, rfl, rfl⟩)
        | (simp at hf)
  | .bool _, h | .int _, h | .text _, h | .opaque _, h | .list _, h | .record _, h
  | .decimal _ _, h | .float _ _, h | .bytes _, h => by cases h

theorem Rounding.put_has (m : Rounding) : HasType (.tag m.name Value.unit) Ty.rounding := by
  cases m <;> exact .tag (ct := Ty.unit) (by simp [Ty.rounding, Fields.find?, Rounding.name]) (.record .nil)

theorem getAll_of {α : Type} {get : Value → Option α} {t : Ty} (hg : ∀ v, HasType v t → ∃ x, get v = some x) :
    ∀ {vs : Values}, AllHave vs t → ∃ l, getAll get vs = some l
  | .nil, _ => ⟨[], rfl⟩
  | .cons v rest, h => by
    cases h with
    | cons hv hrest =>
      obtain ⟨x, hx⟩ := hg v hv
      obtain ⟨l, hl⟩ := getAll_of hg hrest
      exact ⟨x :: l, by simp [getAll, hx, hl]⟩

theorem putAll_have {α : Type} {put : α → Value} {t : Ty} (hp : ∀ x, HasType (put x) t) :
    ∀ (l : List α), AllHave (putAll put l) t
  | [] => .nil
  | x :: rest => .cons (hp x) (putAll_have hp rest)

theorem Base.get_of : ∀ {b : Base} {v : Value}, HasType v b.ty → ∃ x, b.get v = some x
  | .int, _, h => by cases h; exact ⟨_, rfl⟩
  | .text, _, h => by cases h; exact ⟨_, rfl⟩
  | .bool, _, h => by cases h; exact ⟨_, rfl⟩
  | .json, _, h => by cases h; exact ⟨_, rfl⟩
  | .rounding, _, h => by
    obtain ⟨n, p, m, rfl, hm⟩ := Rounding.get_of h
    exact ⟨m, by simp [Base.get, hm]⟩
  | .scalar s, v, h => by
    cases h with
    | scalar hh =>
      obtain ⟨x, hx⟩ := Scalar.read_of_holds hh
      exact ⟨x, by simp [Base.get, hh, hx]⟩
  | .list b, _, h => by
    cases h with
    | list hvs =>
      obtain ⟨l, hl⟩ := getAll_of (fun v hv => Base.get_of (b := b) hv) hvs
      exact ⟨l, by simp [Base.get, hl]⟩
  | .opt b, _, h => by
    obtain ⟨n, p, rfl, hn | ⟨hn, hp⟩⟩ := opt_inv h
    · exact ⟨none, by simp [Base.get, hn]⟩
    · obtain ⟨x, hx⟩ := Base.get_of (b := b) hp
      exact ⟨some x, by simp [Base.get, hn, hx]⟩

theorem Base.put_has : ∀ (b : Base) (x : b.T), HasType (b.put x) b.ty
  | .int, _ => .int
  | .text, _ => .text
  | .bool, _ => .bool
  | .json, _ => .opaque
  | .rounding, m => Rounding.put_has m
  | .scalar s, x => .scalar (s.put_holds x)
  | .list b, l => .list (putAll_have (Base.put_has b) l)
  | .opt _, none => none_has _
  | .opt b, some x => some_has (Base.put_has b x)

theorem applyFn_sound : ∀ (args : List Base) (res : Base) (f : Fn args res) (vs : List Value),
    ArgsHave vs (args.map Base.ty) → ∃ v, applyFn args res f vs = some v ∧ HasType v res.ty
  | [], res, f, vs, h => by
    cases h
    exact ⟨_, rfl, Base.put_has res f⟩
  | a :: rest, res, f, vs, h => by
    cases h with
    | cons hv hvs =>
      obtain ⟨x, hx⟩ := Base.get_of hv
      obtain ⟨v, hv', hvt⟩ := applyFn_sound rest res (f x) _ hvs
      exact ⟨v, by simp [applyFn, hx, hv'], hvt⟩

theorem toList_have : ∀ {vs : Values} {t : Ty}, AllHave vs t → ∀ v ∈ vs.toList, HasType v t
  | .nil, _, _, v, hv => by simp [Values.toList] at hv
  | .cons w rest, _, h, v, hv => by
    cases h with
    | cons hw hrest =>
      simp only [Values.toList, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hw
      · exact toList_have hrest v hv

theorem ofList_have {t : Ty} : ∀ {l : List Value}, (∀ v ∈ l, HasType v t) → AllHave (Values.ofList l) t
  | [], _ => .nil
  | v :: rest, h => .cons (h v (by simp)) (ofList_have (fun w hw => h w (by simp [hw])))

theorem listOf_has {t : Ty} {l : List Value} (h : ∀ v ∈ l, HasType v t) : HasType (Value.listOf l) (.list t) :=
  .list (ofList_have h)

/-- Typed entries in order are a map. -/
theorem map_has {l : List Value} {k v : Ty} (h : ∀ e ∈ l, HasType e (Ty.entry k v)) (ha : Asc l) :
    HasType (Value.listOf l) (.map k v) :=
  .map (ofList_have h) (ascending_iff.mpr (by rw [toList_ofList]; exact ha))

theorem set_has {l : List Value} {t : Ty} (h : ∀ e ∈ l, HasType e t) (ha : Asc l) :
    HasType (Value.listOf l) (.set t) :=
  .set (ofList_have h) (ascending_iff.mpr (by rw [toList_ofList]; exact ha))

theorem map_inv {m : Value} {k v : Ty} (h : HasType m (.map k v)) :
    ∃ vs, m = .list vs ∧ AllHave vs (Ty.entry k v) ∧ (∀ e ∈ vs.toList, HasType e (Ty.entry k v)) ∧ Asc vs.toList := by
  cases h with
  | map hvs ha => exact ⟨_, rfl, hvs, toList_have hvs, ascending_iff.mp ha⟩

theorem set_inv {m : Value} {t : Ty} (h : HasType m (.set t)) :
    ∃ vs, m = .list vs ∧ AllHave vs t ∧ (∀ e ∈ vs.toList, HasType e t) ∧ Asc vs.toList := by
  cases h with
  | set hvs ha => exact ⟨_, rfl, hvs, toList_have hvs, ascending_iff.mp ha⟩

theorem optValue_has {t : Ty} : ∀ {o : Option Value}, (∀ v, o = some v → HasType v t) → HasType (optValue o) (Ty.opt t)
  | none, _ => none_has t
  | some v, h => some_has (h v rfl)

/-- A list of text that reads as a list of numbers is empty. -/
theorem intsOf_text : ∀ {vs : Values} {l : List Int}, AllHave vs .text → intsOf vs = some l → l = []
  | .nil, _, _, h => by simpa [intsOf] using h.symm
  | .cons v rest, _, hv, h => by
    cases hv with
    | cons hv _ => cases hv; simp [intsOf] at h

theorem mem_insertBy {α : Type} (le : α → α → Bool) (x y : α) : ∀ (l : List α), x ∈ insertBy le y l → x = y ∨ x ∈ l
  | [], h => by simpa [insertBy] using h
  | z :: zs, h => by
    simp only [insertBy] at h
    split at h
    · simp only [List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact .inr (.inl rfl)
      · rcases mem_insertBy le x y zs h with rfl | h
        · exact .inl rfl
        · exact .inr (.inr h)
    · simpa using h

theorem mem_sortFold {α : Type} (le : α → α → Bool) (x : α) : ∀ (l acc : List α),
    x ∈ l.foldl (fun sorted y => insertBy le y sorted) acc → x ∈ acc ∨ x ∈ l
  | [], acc, h => .inl h
  | y :: ys, acc, h => by
    simp only [List.foldl_cons] at h
    rcases mem_sortFold le x ys _ h with h | h
    · rcases mem_insertBy le x y acc h with rfl | h
      · exact .inr (by simp)
      · exact .inl h
    · exact .inr (by simp [h])

/-- A sort gives nothing that wasn't there. -/
theorem mem_sortL {α : Type} (le : α → α → Bool) {x : α} {l : List α} (h : x ∈ sortL le l) : x ∈ l := by
  rcases mem_sortFold le x l [] h with h | h
  · simp at h
  · exact h

theorem mem_sortedPairs {α : Type} (le : α × Value → α × Value → Bool) {ks : List α} {vs : List Value} {v : Value}
    (h : v ∈ (sortL le (ks.zip vs)).map (·.2)) : v ∈ vs := by
  obtain ⟨⟨k, w⟩, hp, rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip (mem_sortL le hp)).2

theorem zip_has {a b : Ty} : ∀ {xs ys : List Value}, (∀ x ∈ xs, HasType x a) → (∀ y ∈ ys, HasType y b) →
    ∀ v ∈ List.zipWith Value.pair xs ys, HasType v (Ty.pair a b)
  | [], _, _, _, v, h => by simp at h
  | _ :: _, [], _, _, v, h => by simp at h
  | x :: xs, y :: ys, hx, hy, v, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact .record (.cons (hx x (by simp)) (.cons (hy y (by simp)) .nil))
    · exact zip_has (fun x' hx' => hx x' (by simp [hx'])) (fun y' hy' => hy y' (by simp [hy'])) v h

theorem flattenVals_sound {t : Ty} : ∀ {vss : Values}, AllHave vss (.list t) →
    ∃ l, flattenVals vss = some l ∧ ∀ v ∈ l, HasType v t
  | .nil, _ => ⟨[], rfl, by simp⟩
  | .cons w rest, h => by
    cases h with
    | cons hw hrest =>
      cases hw with
      | list hxs =>
        rename_i xs
        obtain ⟨l, hl, hlt⟩ := flattenVals_sound hrest
        refine ⟨xs.toList ++ l, by simp [flattenVals, hl], fun v hv => ?_⟩
        rcases List.mem_append.mp hv with hv | hv
        · exact toList_have hxs v hv
        · exact hlt v hv

theorem mem_distinctL : ∀ (l : List Value) (v : Value), v ∈ distinctL l → v ∈ l
  | [], v, h => by simp [distinctL] at h
  | w :: rest, v, h => by
    simp only [distinctL, List.mem_cons, List.mem_filter] at h ⊢
    rcases h with rfl | ⟨h, _⟩
    · exact .inl rfl
    · exact .inr (mem_distinctL rest v h)

/-- The operation gives only what its list holds. -/
def Gen.Keeps : Gen → Prop
  | .sub f => ∀ l v, v ∈ f l → v ∈ l
  | .subN f => ∀ l n v, v ∈ f l n → v ∈ l
  | .pick f => ∀ l v, f l = some v → v ∈ l
  | .pickN f => ∀ l n v, f l n = some v → v ∈ l

theorem Op.gen_keeps {op : Op} {g : Gen} (h : op.gen? = some g) : g.Keeps := by
  cases op <;> simp [Op.gen?] at h <;> subst h <;> simp only [Gen.Keeps]
  case first =>
    intro l v hv
    cases l with
    | nil => simp at hv
    | cons a rest => simp at hv; simp [hv]
  case last => exact fun l v hv => List.mem_of_getLast? hv
  case take => exact fun l n v hv => List.mem_of_mem_take hv
  case drop => exact fun l n v hv => List.mem_of_mem_drop hv
  case reverse => exact fun l v hv => List.mem_reverse.mp hv
  case distinct => exact mem_distinctL

theorem Gen.sound {g : Gen} (hk : g.Keeps) {tys : List Ty} {t : Ty} {vs : List Value}
    (hs : g.sig tys = some t) (hv : ArgsHave vs tys) : ∃ v, g.run vs = some v ∧ HasType v t := by
  unfold Gen.sig at hs
  split at hs
  · simp at hs; subst hs
    obtain ⟨a, rfl, ha⟩ := hv.one
    cases ha with
    | list hvs => exact ⟨_, rfl, listOf_has fun v hv => toList_have hvs v (hk _ v hv)⟩
  · simp at hs; subst hs
    obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
    cases hb
    cases ha with
    | list hvs => exact ⟨_, rfl, listOf_has fun v hv => toList_have hvs v (hk _ _ v hv)⟩
  · simp at hs; subst hs
    obtain ⟨a, rfl, ha⟩ := hv.one
    cases ha with
    | list hvs => exact ⟨_, rfl, optValue_has fun v hv => toList_have hvs v (hk _ v hv)⟩
  · simp at hs; subst hs
    obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
    cases hb
    cases ha with
    | list hvs => exact ⟨_, rfl, optValue_has fun v hv => toList_have hvs v (hk _ _ v hv)⟩
  · simp at hs

/-- A call whose arguments have the types the operation takes has a value of the type it gives. -/
theorem Op.sound {op : Op} {tys : List Ty} {t : Ty} {vs : List Value}
    (hs : op.sig tys = .ok t) (hv : ArgsHave vs tys) : ∃ v, op.run vs = some v ∧ HasType v t := by
  unfold Op.sig at hs
  unfold Op.run
  cases hm : op.mono? with
  | some m =>
    simp only [hm] at hs ⊢
    split at hs
    · rename_i htys
      simp at hs
      subst hs htys
      exact applyFn_sound m.args m.res m.f vs hv
    · simp at hs
  | none =>
    simp only [hm] at hs ⊢
    cases hg : op.gen? with
    | some g =>
      simp only [hg] at hs ⊢
      split at hs
      · rename_i hsig
        simp at hs
        subst hs
        exact Gen.sound (Op.gen_keeps hg) hsig hv
      · simp at hs
    | none =>
    simp only [hg] at hs ⊢
    cases op <;> first | (simp [Op.mono?] at hm; done) | (simp [Op.gen?] at hg; done) | skip
    case default =>
      rcases tys with _ | ⟨x, _ | ⟨d, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        simp only at hs
        split at hs
        · rename_i pt hopt
          split at hs
          · rename_i hdt
            simp at hs
            subst hs hdt
            have hxo := optOf_eq hopt
            subst hxo
            obtain ⟨n, p, rfl, hn | ⟨hn, hp⟩⟩ := opt_inv ha
            · exact ⟨_, by simp [hn], hb⟩
            · exact ⟨_, by simp [hn], hp⟩
          · simp at hs
        · simp at hs
      · simp at hs
    case size =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x with
        | text => simp at hs; subst hs; cases ha; exact ⟨.int _, rfl, .int⟩
        | scalar sc =>
          cases sc <;> simp at hs
          subst hs
          cases ha with
          | scalar hh =>
            obtain ⟨bs, rfl, _⟩ := Scalar.bytes_inv hh
            exact ⟨.int _, rfl, .int⟩
        | map k v =>
          simp at hs; subst hs
          obtain ⟨vs, rfl, _⟩ := map_inv ha
          exact ⟨.int _, rfl, .int⟩
        | set et =>
          simp at hs; subst hs
          obtain ⟨vs, rfl, _⟩ := set_inv ha
          exact ⟨.int _, rfl, .int⟩
        | _ => simp at hs
      · simp at hs
    case slice =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩
      · simp at hs
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := hv.three
        cases x with
        | text =>
          cases y <;> cases z <;> simp at hs
          subst hs; cases ha; cases hb; cases hc
          exact ⟨.text _, rfl, .text⟩
        | scalar sc =>
          cases sc <;> cases y <;> cases z <;> simp at hs
          subst hs; cases hb; cases hc
          cases ha with
          | scalar hh =>
            obtain ⟨bs, rfl, hall⟩ := Scalar.bytes_inv hh
            exact ⟨.bytes _, rfl, .scalar (Scalar.bytes_of
              (fun b hb => hall b (List.mem_of_mem_take (List.mem_of_mem_drop hb))))⟩
        | _ => simp at hs
      · simp at hs
    case toText =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x with
        | int => simp at hs; subst hs; cases ha; exact ⟨.text _, rfl, .text⟩
        | bool => simp at hs; subst hs; cases ha; exact ⟨.text _, rfl, .text⟩
        | «opaque» => simp at hs; subst hs; cases ha; exact ⟨.text _, rfl, .text⟩
        | scalar sc =>
          by_cases hx : sc.texted = true
          · simp [hx] at hs
            subst hs
            cases ha with
            | scalar hh =>
              rcases Scalar.texted_shape hx hh with ⟨i, rfl⟩ | ⟨u, n, rfl⟩ | ⟨tx, rfl⟩ <;> exact ⟨.text _, rfl, .text⟩
          · simp [hx] at hs
        | _ => simp at hs
      · simp at hs
    case contains =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        cases x with
        | text =>
          cases y <;> simp at hs
          subst hs; cases ha; cases hb
          exact ⟨.bool _, rfl, .bool⟩
        | list et =>
          by_cases hy : y = et
          · subst hy
            simp at hs
            subst hs
            cases ha with
            | list hvs => exact ⟨.bool _, rfl, .bool⟩
          · simp [hy] at hs
        | _ => simp at hs
      · simp at hs
    case indexOf =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        cases x with
        | text =>
          cases y <;> simp at hs
          subst hs; cases ha; cases hb
          exact ⟨_, rfl, Base.put_has (.opt .int) _⟩
        | list et =>
          by_cases hy : y = et
          · subst hy
            simp at hs
            subst hs
            cases ha with
            | list hvs => exact ⟨_, rfl, Base.put_has (.opt .int) _⟩
          · simp [hy] at hs
        | _ => simp at hs
      · simp at hs
    case flatten =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x with
        | list it =>
          cases it with
          | list et =>
            simp at hs; subst hs
            cases ha with
            | list hvs =>
              obtain ⟨l, hl, hlt⟩ := flattenVals_sound hvs
              exact ⟨Value.listOf l, by simp [hl], listOf_has hlt⟩
          | _ => simp at hs
        | _ => simp at hs
      · simp at hs
    case sort =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x with
        | list it =>
          by_cases hk : it.sortable = true
          · simp [hk] at hs; subst hs
            cases ha with
            | list hvs => exact ⟨_, rfl, listOf_has fun w hw => toList_have hvs w (mem_sortL _ hw)⟩
          · simp [hk] at hs
        | _ => simp at hs
      · simp at hs
    case get =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        cases x with
        | list et =>
          cases y with
          | int =>
            simp at hs; subst hs
            cases hb
            cases ha with
            | list hvs =>
              refine ⟨_, rfl, optValue_has fun w hw => toList_have hvs w ?_⟩
              split at hw
              · simp at hw
              · exact List.mem_of_getElem? hw
          | _ => simp at hs
        | «opaque» =>
          cases y with
          | text =>
            simp at hs; subst hs
            cases ha; cases hb
            refine ⟨_, rfl, optValue_has fun w hw => ?_⟩
            obtain ⟨j, _, rfl⟩ := Option.map_eq_some_iff.mp hw
            exact .opaque
          | _ => simp at hs
        | _ => simp at hs
      · simp at hs
    case zip =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        cases x with
        | list at' =>
          cases y with
          | list bt =>
            simp at hs; subst hs
            cases ha with
            | list hxs =>
              cases hb with
              | list hys => exact ⟨_, rfl, listOf_has (zip_has (toList_have hxs) (toList_have hys))⟩
          | _ => simp at hs
        | _ => simp at hs
      · simp at hs
    case toInt =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x with
        | scalar sc =>
          by_cases hz : sc.sized = true
          · simp [hz] at hs
            subst hs
            cases ha with
            | scalar hh =>
              obtain ⟨i, rfl⟩ := Scalar.sized_int hz hh
              exact ⟨.int i, rfl, .int⟩
          · simp [hz] at hs
        | _ => simp at hs
      · simp at hs

    case lookup =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        cases x with
        | map k v =>
          by_cases hy : y = k
          · subst hy
            simp at hs; subst hs
            obtain ⟨vs, rfl, _, hall, _⟩ := map_inv ha
            refine ⟨_, rfl, optValue_has fun w hw => ?_⟩
            obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hw
            exact entryValue_has (hall e (List.mem_of_find?_eq_some he))
          · simp [hy] at hs
        | _ => simp at hs
      · simp at hs
    case hasKey =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        cases x with
        | map k v =>
          by_cases hy : y = k
          · subst hy
            simp at hs; subst hs
            obtain ⟨vs, rfl, _⟩ := map_inv ha
            exact ⟨.bool _, rfl, .bool⟩
          · simp [hy] at hs
        | _ => simp at hs
      · simp at hs
    case put =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩
      · simp at hs
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := hv.three
        cases x with
        | map k v =>
          by_cases hy : y = k ∧ z = v
          · obtain ⟨rfl, rfl⟩ := hy
            simp at hs; subst hs
            obtain ⟨vs, rfl, _, hall, hasc⟩ := map_inv ha
            refine ⟨_, rfl, map_has (fun e he => ?_) (insertK_asc hasc)⟩
            rcases insertK_mem he with rfl | he
            · exact entry_has hb hc
            · exact hall e he
          · simp [hy] at hs
        | _ => simp at hs
      · simp at hs
    case remove =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        cases x with
        | map k v =>
          by_cases hy : y = k
          · subst hy
            simp at hs; subst hs
            obtain ⟨vs, rfl, _, hall, hasc⟩ := map_inv ha
            exact ⟨_, rfl, map_has (fun e he => hall e (List.mem_filter.mp he).1) (hasc.filter _)⟩
          · simp [hy] at hs
        | set et =>
          by_cases hy : y = et
          · subst hy
            simp at hs; subst hs
            obtain ⟨vs, rfl, _, hall, hasc⟩ := set_inv ha
            exact ⟨_, rfl, set_has (fun e he => hall e (List.mem_filter.mp he).1) (hasc.filter _)⟩
          · simp [hy] at hs
        | _ => simp at hs
      · simp at hs
    case keys =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x with
        | map k v =>
          simp at hs; subst hs
          obtain ⟨vs, rfl, _, hall, _⟩ := map_inv ha
          refine ⟨_, rfl, listOf_has fun w hw => ?_⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
          exact entryKey_has (hall e he)
        | _ => simp at hs
      · simp at hs
    case values =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x with
        | map k v =>
          simp at hs; subst hs
          obtain ⟨vs, rfl, _, hall, _⟩ := map_inv ha
          refine ⟨_, rfl, listOf_has fun w hw => ?_⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
          exact entryValue_has (hall e he)
        | _ => simp at hs
      · simp at hs
    case entries =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x with
        | map k v =>
          simp at hs; subst hs
          obtain ⟨vs, rfl, hvs, _⟩ := map_inv ha
          exact ⟨_, rfl, .list hvs⟩
        | _ => simp at hs
      · simp at hs
    case toMap =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x with
        | list et =>
          simp only at hs
          split at hs
          · rename_i k v hent
            have := entryOf_eq hent
            subst this
            split at hs
            · simp at hs; subst hs
              cases ha with
              | list hvs =>
                refine ⟨_, rfl, map_has (fun e he => ?_) (insertAll_asc (by simp [Asc]))⟩
                rcases insertAll_mem he with he | he
                · exact toList_have hvs e he
                · simp at he
            · simp at hs
          · simp at hs
        | _ => simp at hs
      · simp at hs
    case has =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        cases x with
        | set et =>
          by_cases hy : y = et
          · subst hy
            simp at hs; subst hs
            obtain ⟨vs, rfl, _⟩ := set_inv ha
            exact ⟨.bool _, rfl, .bool⟩
          · simp [hy] at hs
        | _ => simp at hs
      · simp at hs
    case add =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        cases x with
        | set et =>
          by_cases hy : y = et
          · subst hy
            simp at hs; subst hs
            obtain ⟨vs, rfl, _, hall, hasc⟩ := set_inv ha
            refine ⟨_, rfl, set_has (fun e he => ?_) (insertK_asc hasc)⟩
            rcases insertK_mem he with rfl | he
            · exact hb
            · exact hall e he
          · simp [hy] at hs
        | _ => simp at hs
      · simp at hs
    case union =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        cases x with
        | set et =>
          cases y with
          | set eu =>
            by_cases hy : eu = et
            · subst hy
              simp at hs; subst hs
              obtain ⟨vs, rfl, _, hall, hasc⟩ := set_inv ha
              obtain ⟨ws, rfl, _, hallw, _⟩ := set_inv hb
              refine ⟨_, rfl, set_has (fun e he => ?_) (insertAll_asc hasc)⟩
              rcases insertAll_mem he with he | he
              · exact hallw e he
              · exact hall e he
            · simp [hy] at hs
          | _ => simp at hs
        | _ => simp at hs
      · simp at hs
    case intersect =>
      rcases tys with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · simp at hs
      · simp at hs
      · obtain ⟨a, b, rfl, ha, hb⟩ := hv.two
        cases x with
        | set et =>
          cases y with
          | set eu =>
            by_cases hy : eu = et
            · subst hy
              simp at hs; subst hs
              obtain ⟨vs, rfl, _, hall, hasc⟩ := set_inv ha
              obtain ⟨ws, rfl, _⟩ := set_inv hb
              exact ⟨_, rfl, set_has (fun e he => hall e (List.mem_filter.mp he).1) (hasc.filter _)⟩
            · simp [hy] at hs
          | _ => simp at hs
        | _ => simp at hs
      · simp at hs
    case toList =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x with
        | set et =>
          simp at hs; subst hs
          obtain ⟨vs, rfl, hvs, _⟩ := set_inv ha
          exact ⟨_, rfl, .list hvs⟩
        | _ => simp at hs
      · simp at hs
    case toSet =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x with
        | list et =>
          by_cases hk : et.isKey = true
          · simp [hk] at hs; subst hs
            cases ha with
            | list hvs =>
              refine ⟨_, rfl, set_has (fun e he => ?_) (insertAll_asc (by simp [Asc]))⟩
              rcases insertAll_mem he with he | he
              · exact toList_have hvs e he
              · simp at he
          · simp [hk] at hs
        | _ => simp at hs
      · simp at hs

end Flow
