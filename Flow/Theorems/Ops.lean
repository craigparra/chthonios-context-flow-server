import Flow.Typing
import Flow.Eval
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
  | .bool _, _, h | .int _, _, h | .text _, _, h | .opaque _, _, h | .list _, _, h | .record _, _, h => by cases h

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

theorem optOf_eq {x t : Ty} (h : x.optOf? = some t) : x = Ty.opt t := by
  unfold Ty.optOf? at h
  split at h
  · simp at h; subst h; rfl
  · simp at h

theorem Base.get_of : ∀ {b : Base} {v : Value}, HasType v b.ty → ∃ x, b.get v = some x
  | .int, _, h => by cases h; exact ⟨_, rfl⟩
  | .text, _, h => by cases h; exact ⟨_, rfl⟩
  | .bool, _, h => by cases h; exact ⟨_, rfl⟩
  | .texts, _, h => by
    cases h with
    | list hvs => obtain ⟨l, hl⟩ := textsOf_of hvs; exact ⟨l, by simp [Base.get, hl]⟩
  | .ints, _, h => by
    cases h with
    | list hvs => obtain ⟨l, hl⟩ := intsOf_of hvs; exact ⟨l, by simp [Base.get, hl]⟩
  | .intOpt, _, h => by
    obtain ⟨n, p, rfl, hn | ⟨hn, hp⟩⟩ := opt_inv h
    · exact ⟨none, by simp [Base.get, hn]⟩
    · cases hp with
      | int => simp [Base.get, hn]

theorem Base.put_has : ∀ (b : Base) (x : b.T), HasType (b.put x) b.ty
  | .int, _ => .int
  | .text, _ => .text
  | .bool, _ => .bool
  | .texts, l => .list (texts_have l)
  | .ints, l => .list (ints_have l)
  | .intOpt, none => none_has _
  | .intOpt, some _ => some_has .int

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
    cases op <;> first | (simp [Op.mono?] at hm; done) | skip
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
    case toText =>
      rcases tys with _ | ⟨x, _ | ⟨_, _⟩⟩
      · simp at hs
      · obtain ⟨a, rfl, ha⟩ := hv.one
        cases x <;> simp at hs <;> subst hs <;> cases ha <;> exact ⟨.text _, rfl, .text⟩
      · simp at hs

end Flow
