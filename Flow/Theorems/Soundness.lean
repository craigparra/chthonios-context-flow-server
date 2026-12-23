import Flow.Typing
import Flow.Eval
import Flow.Fits
import Flow.Theorems.Ops
/-! Theorem 1: an expression that passes the type checker evaluates to a value of its type. -/
namespace Flow

variable {wd : World}

/-- Every name the context gives a type has a value of that type in the environment. -/
def EnvHasType (env : Env) (ctx : Ctx) : Prop :=
  ∀ x t, ctx.lookup x = some t → ∃ v, env.lookup x = some v ∧ HasType v t

mutual
theorem hasType_sound : ∀ (v : Value) (t : Ty), hasType v t = true → HasType v t
  | .bool _, t, h => by cases t <;> simp [hasType] at h <;> first | exact .bool | exact .scalar h
  | .int _, t, h => by cases t <;> simp [hasType] at h <;> first | exact .int | exact .scalar h
  | .text _, t, h => by cases t <;> simp [hasType] at h <;> first | exact .text | exact .scalar h
  | .opaque _, t, h => by cases t <;> simp [hasType] at h <;> first | exact .opaque | exact .scalar h
  | .decimal _ _, t, h => by cases t <;> simp [hasType] at h; exact .scalar h
  | .float _ _, t, h => by cases t <;> simp [hasType] at h; exact .scalar h
  | .bytes _, t, h => by cases t <;> simp [hasType] at h; exact .scalar h
  | .list vs, t, h => by
    cases t <;> simp [hasType] at h
    case scalar => exact .scalar h
    case map => exact .map (allHave_sound vs _ h.1) h.2
    case set => exact .set (allHave_sound vs _ h.1) h.2
    case list => exact .list (allHave_sound vs _ h)
  | .record fs, t, h => by
    cases t <;> simp [hasType] at h
    · exact .scalar h
    exact .record (fieldsHave_sound fs _ h)
  | .tag n p, t, h => by
    cases t <;> simp [hasType] at h
    · exact .scalar h
    split at h
    · rename_i ct hf
      exact .tag hf (hasType_sound p ct h)
    · simp at h
theorem allHave_sound : ∀ (vs : Values) (t : Ty), allHave vs t = true → AllHave vs t
  | .nil, _, _ => .nil
  | .cons v vs, t, h => by
    simp [allHave] at h
    exact .cons (hasType_sound v t h.1) (allHave_sound vs t h.2)
theorem fieldsHave_sound : ∀ (fs : VFields) (ts : Fields), fieldsHave fs ts = true → FieldsHave fs ts
  | .nil, ts, h => by cases ts <;> simp [fieldsHave] at h; exact .nil
  | .cons n v vs, ts, h => by
    cases ts <;> simp [fieldsHave] at h
    obtain ⟨⟨rfl, hv⟩, hr⟩ := h
    exact .cons (hasType_sound v _ hv) (fieldsHave_sound vs _ hr)
end

mutual
theorem hasType_complete : ∀ (v : Value) (t : Ty), HasType v t → hasType v t = true
  | .bool _, _, h => by cases h <;> simp [hasType, *]
  | .int _, _, h => by cases h <;> simp [hasType, *]
  | .text _, _, h => by cases h <;> simp [hasType, *]
  | .opaque _, _, h => by cases h <;> simp [hasType, *]
  | .decimal _ _, _, h => by cases h; simp [hasType, *]
  | .float _ _, _, h => by cases h; simp [hasType, *]
  | .bytes _, _, h => by cases h; simp [hasType, *]
  | .list vs, _, h => by
    cases h with
    | list h => simp [hasType, allHave_complete vs _ h]
    | map h ha => simp [hasType, allHave_complete vs _ h, ha]
    | set h ha => simp [hasType, allHave_complete vs _ h, ha]
    | scalar h => simp [hasType, h]
  | .record fs, _, h => by
    cases h with
    | record h => simp [hasType, fieldsHave_complete fs _ h]
    | scalar h => simp [hasType, h]
  | .tag n p, _, h => by
    cases h with
    | tag hf hp => simp [hasType, hf, hasType_complete p _ hp]
    | scalar h => simp [hasType, h]
theorem allHave_complete : ∀ (vs : Values) (t : Ty), AllHave vs t → allHave vs t = true
  | .nil, _, _ => by simp [allHave]
  | .cons v vs, t, h => by
    cases h with | cons hv hr => simp [allHave, hasType_complete v t hv, allHave_complete vs t hr]
theorem fieldsHave_complete : ∀ (fs : VFields) (ts : Fields), FieldsHave fs ts → fieldsHave fs ts = true
  | .nil, _, h => by cases h; simp [fieldsHave]
  | .cons n v vs, _, h => by
    cases h with | cons hv hr => simp [fieldsHave, hasType_complete v _ hv, fieldsHave_complete vs _ hr]
end

/-- `hasType` decides `HasType`. -/
theorem hasType_iff {v : Value} {t : Ty} : hasType v t = true ↔ HasType v t :=
  ⟨hasType_sound v t, hasType_complete v t⟩

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem mapError_ok {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => simp [Except.mapError] at h
  | ok b => simpa [Except.mapError] using h

theorem agree_ok {expect : Option Ty} {t t' : Ty} (h : agree expect t = .ok t') :
    t' = t ∧ ∀ w, expect = some w → t' = w := by
  cases expect with
  | none => simp [agree, pure, Except.pure] at h; simp [h]
  | some w =>
    simp only [agree] at h
    split at h
    · simp [pure, Except.pure] at h; subst h; rename_i hw; simp [hw]
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem env_extend {env : Env} {ctx : Ctx} {x : String} {v : Value} {t : Ty}
    (h : EnvHasType env ctx) (hv : HasType v t) : EnvHasType ((x, v) :: env) ((x, t) :: ctx) := by
  intro y ty hy
  simp only [List.lookup_cons] at hy ⊢
  split at hy
  · simp at hy; subst hy; exact ⟨v, rfl, hv⟩
  · exact h y ty hy

theorem find_field : ∀ (vs : VFields) (ts : Fields) (f : String) (t : Ty),
    FieldsHave vs ts → ts.find? f = some t → ∃ v, vs.find? f = some v ∧ HasType v t
  | .nil, _, f, t, h, hf => by cases h; simp [Fields.find?] at hf
  | .cons n v vs, _, f, t, h, hf => by
    cases h with
    | cons hv hr =>
      simp only [Fields.find?, VFields.find?] at hf ⊢
      split at hf
      · simp at hf; subst hf; rename_i hn; simp [hn]; exact hv
      · rename_i hn; simp [hn]; exact find_field vs _ f t hr hf

theorem bool_inv {v : Value} (h : HasType v .bool) : ∃ b, v = .bool b := by cases h; exact ⟨_, rfl⟩
theorem int_inv {v : Value} (h : HasType v .int) : ∃ i, v = .int i := by cases h; exact ⟨_, rfl⟩
theorem text_inv {v : Value} (h : HasType v .text) : ∃ s, v = .text s := by cases h; exact ⟨_, rfl⟩
theorem list_inv {v : Value} {t : Ty} (h : HasType v (.list t)) : ∃ vs, v = .list vs ∧ AllHave vs t := by
  cases h with | list h => exact ⟨_, rfl, h⟩
theorem record_inv {v : Value} {ts : Fields} (h : HasType v (.record ts)) :
    ∃ fs, v = .record fs ∧ FieldsHave fs ts := by
  cases h with | record h => exact ⟨_, rfl, h⟩
theorem union_inv {v : Value} {cs : Fields} (h : HasType v (.union cs)) :
    ∃ n p ct, v = .tag n p ∧ cs.find? n = some ct ∧ HasType p ct := by
  cases h with | tag hf hp => exact ⟨_, _, _, rfl, hf, hp⟩

theorem append_sound {t : Ty} : ∀ (a b : Values), AllHave a t → AllHave b t → AllHave (a.append b) t
  | .nil, _, _, hb => hb
  | .cons v rest, b, ha, hb => by
    cases ha with | cons hv hr => exact .cons hv (append_sound rest b hr hb)

theorem mapVals_sound {f : Value → Option Value} {et bt : Ty}
    (hf : ∀ v, HasType v et → ∃ w, f v = some w ∧ HasType w bt) :
    ∀ vs, AllHave vs et → ∃ ws, mapVals f vs = some ws ∧ AllHave ws bt
  | .nil, _ => ⟨.nil, rfl, .nil⟩
  | .cons v rest, h => by
    cases h with
    | cons hv hr =>
      obtain ⟨w, hw, hwt⟩ := hf v hv
      obtain ⟨ws, hws, hwst⟩ := mapVals_sound hf rest hr
      exact ⟨.cons w ws, by simp [mapVals, hw, hws], .cons hwt hwst⟩

theorem filterVals_sound {f : Value → Option Value} {et : Ty}
    (hf : ∀ v, HasType v et → ∃ w, f v = some w ∧ HasType w .bool) :
    ∀ vs, AllHave vs et → ∃ ws, filterVals f vs = some ws ∧ AllHave ws et
  | .nil, _ => ⟨.nil, rfl, .nil⟩
  | .cons v rest, h => by
    cases h with
    | cons hv hr =>
      obtain ⟨w, hw, hwt⟩ := hf v hv
      obtain ⟨b, rfl⟩ := bool_inv hwt
      obtain ⟨ws, hws, hwst⟩ := filterVals_sound hf rest hr
      cases b
      · exact ⟨ws, by simp [filterVals, hw, hws], hwst⟩
      · exact ⟨.cons v ws, by simp [filterVals, hw, hws], .cons hv hwst⟩

theorem allVals_sound {f : Value → Option Value} {et : Ty}
    (hf : ∀ v, HasType v et → ∃ w, f v = some w ∧ HasType w .bool) :
    ∀ vs, AllHave vs et → ∃ b, allVals f vs = some b
  | .nil, _ => ⟨true, rfl⟩
  | .cons v rest, h => by
    cases h with
    | cons hv hr =>
      obtain ⟨w, hw, hwt⟩ := hf v hv
      obtain ⟨b, rfl⟩ := bool_inv hwt
      obtain ⟨bs, hbs⟩ := allVals_sound hf rest hr
      exact ⟨b && bs, by simp [allVals, hw, hbs]⟩

theorem anyVals_sound {f : Value → Option Value} {et : Ty}
    (hf : ∀ v, HasType v et → ∃ w, f v = some w ∧ HasType w .bool) :
    ∀ vs, AllHave vs et → ∃ b, anyVals f vs = some b
  | .nil, _ => ⟨false, rfl⟩
  | .cons v rest, h => by
    cases h with
    | cons hv hr =>
      obtain ⟨w, hw, hwt⟩ := hf v hv
      obtain ⟨b, rfl⟩ := bool_inv hwt
      obtain ⟨bs, hbs⟩ := anyVals_sound hf rest hr
      exact ⟨b || bs, by simp [anyVals, hw, hbs]⟩

theorem foldVals_sound {f : Value → Value → Option Value} {et ti : Ty}
    (hf : ∀ a v, HasType a ti → HasType v et → ∃ w, f a v = some w ∧ HasType w ti) :
    ∀ vs init, AllHave vs et → HasType init ti → ∃ w, foldVals f init vs = some w ∧ HasType w ti
  | .nil, init, _, hi => ⟨init, rfl, hi⟩
  | .cons v rest, init, h, hi => by
    cases h with
    | cons hv hr =>
      obtain ⟨w, hw, hwt⟩ := hf init v hi hv
      obtain ⟨r, hr', hrt⟩ := foldVals_sound hf rest w hr hwt
      exact ⟨r, by simp [foldVals, hw, hr'], hrt⟩

local macro "bad" h:ident : tactic =>
  `(tactic| simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at $h:ident)

/-- What `typeOf` promises: the expected type is the type found, and evaluation gives a value of it. -/
abbrev Sound (wd : World) (ctx : Ctx) (expect : Option Ty) (e : Expr) (t : Ty) : Prop :=
  (∀ w, expect = some w → t = w) ∧
    ∀ env, EnvHasType env ctx → ∃ v, eval wd env e = some v ∧ HasType v t

theorem find_names : ∀ (cs : Fields) (n : String) (ct : Ty), cs.find? n = some ct → n ∈ cs.names
  | .nil, _, _, h => by simp [Fields.find?] at h
  | .cons m t rest, n, ct, h => by
    simp only [Fields.find?] at h
    simp only [Fields.names, List.mem_cons]
    split at h
    · rename_i hm; exact .inl hm.symm
    · exact .inr (find_names rest n ct h)

/-- An operator on a scalar gives a value of the type `BinOp.scalar?` says. -/
theorem BinOp.scalar_sound {op : BinOp} {s : Scalar} {rt t : Ty} {a b : Value}
    (hsig : op.scalar? s = some (rt, t)) (ha : s.holds a = true) (hb : HasType b rt) :
    ∃ v, evalBin op a b = some v ∧ HasType v t := by
  have hb' := hasType_complete _ _ hb
  cases op <;> cases s <;> simp [BinOp.scalar?, Scalar.ordered] at hsig <;> obtain ⟨rfl, rfl⟩ := hsig <;>
    cases a <;> simp [Scalar.holds, Scalar.bounds?, Scalar.range?] at ha <;>
    cases b <;> simp [hasType, Scalar.holds, Scalar.bounds?, Scalar.range?] at hb' <;>
    first
      | exact ⟨_, rfl, .bool⟩
      | exact ⟨_, rfl, .scalar (by simp [Scalar.holds])⟩

theorem leftInt_ok {first : Except String Ty} {arith : Bool} {again : Unit → Except String Ty} {tl : Ty}
    (h : leftInt first arith again = .ok tl) : (first = .ok .int ∧ tl = .int) ∨ again () = .ok tl := by
  unfold leftInt at h
  split at h
  · simp at h
    exact .inl ⟨rfl, h.symm⟩
  · split at h
    · obtain ⟨t', hf, ha⟩ := bind_ok h
      obtain ⟨rfl, hw⟩ := agree_ok ha
      have := hw _ rfl
      subst this
      exact .inl ⟨hf, rfl⟩
    · exact .inr h

theorem bin_sound {ctx : Ctx} {expect : Option Ty} {l r : Expr} {op : BinOp} {t : Ty}
    (hl : ∀ ex t, typeOf ctx ex l = .ok t → Sound wd ctx ex l t)
    (hr : ∀ ex t, typeOf ctx ex r = .ok t → Sound wd ctx ex r t)
    (h : typeOf ctx expect (.bin op l r) = .ok t) : Sound wd ctx expect (.bin op l r) t := by
  -- The left operand is a scalar: the operator is typed by `BinOp.scalar?`.
  have scalar : ∀ {s : Scalar}, typeOf ctx none l = .ok (.scalar s) →
      (match op.scalar? s with
        | some (rt, t) => do
          let _ ← typeOf ctx (some rt) r
          agree expect t
        | none => throw (s!"{op.show} isn't for {s.name}" ++ (if s.sized then ": use to_int(x)" else ""))) = .ok t →
      Sound wd ctx expect (.bin op l r) t := by
    intro s hl' h
    split at h
    · rename_i rt t' hsig
      obtain ⟨tr, hr', h⟩ := bind_ok h
      obtain ⟨rfl, hw⟩ := agree_ok h
      have htr := (hr _ _ hr').1 _ rfl
      subst htr
      refine ⟨hw, fun env henv => ?_⟩
      obtain ⟨a, ha, hat⟩ := (hl _ _ hl').2 env henv
      obtain ⟨b, hb, hbt⟩ := (hr _ _ hr').2 env henv
      cases hat with
      | scalar hh =>
        obtain ⟨v, hv, hvt⟩ := BinOp.scalar_sound hsig hh hbt
        exact ⟨v, by simp [eval, ha, hb, hv], hvt⟩
    · bad h
  cases op <;> simp only [typeOf] at h
  case concat =>
    obtain ⟨tl, hl', h⟩ := bind_ok h
    split at h
    · obtain ⟨tr, hr', h⟩ := bind_ok h
      bad h
      subst h
      refine ⟨(hl _ _ hl').1, fun env henv => ?_⟩
      obtain ⟨a, ha, hat⟩ := (hl _ _ hl').2 env henv
      obtain ⟨b, hb, hbt⟩ := (hr _ _ hr').2 env henv
      have := (hr _ _ hr').1 _ rfl
      subst this
      obtain ⟨x, rfl⟩ := text_inv hat
      obtain ⟨y, rfl⟩ := text_inv hbt
      exact ⟨.text (x ++ y), by simp [eval, ha, hb, evalBin], .text⟩
    · obtain ⟨tr, hr', h⟩ := bind_ok h
      bad h
      subst h
      refine ⟨(hl _ _ hl').1, fun env henv => ?_⟩
      obtain ⟨a, ha, hat⟩ := (hl _ _ hl').2 env henv
      obtain ⟨b, hb, hbt⟩ := (hr _ _ hr').2 env henv
      have := (hr _ _ hr').1 _ rfl
      subst this
      obtain ⟨x, rfl, hx⟩ := list_inv hat
      obtain ⟨y, rfl, hy⟩ := list_inv hbt
      exact ⟨.list (x.append y), by simp [eval, ha, hb, evalBin], .list (append_sound x y hx hy)⟩
    · obtain ⟨tr, hr', h⟩ := bind_ok h
      bad h
      subst h
      refine ⟨(hl _ _ hl').1, fun env henv => ?_⟩
      obtain ⟨a, ha, hat⟩ := (hl _ _ hl').2 env henv
      obtain ⟨b, hb, hbt⟩ := (hr _ _ hr').2 env henv
      have := (hr _ _ hr').1 _ rfl
      subst this
      cases hat with
      | scalar hx =>
        cases hbt with
        | scalar hy =>
          obtain ⟨x, rfl, hx'⟩ := Scalar.bytes_inv hx
          obtain ⟨y, rfl, hy'⟩ := Scalar.bytes_inv hy
          exact ⟨.bytes (x ++ y), by simp [eval, ha, hb, evalBin], .scalar (Scalar.bytes_of (fun b hb => by
            rcases List.mem_append.mp hb with h | h
            · exact hx' b h
            · exact hy' b h))⟩
    · bad h
  case eq =>
    obtain ⟨tl, hl', h⟩ := bind_ok h
    obtain ⟨tr, hr', h⟩ := bind_ok h
    obtain ⟨rfl, hw⟩ := agree_ok h
    refine ⟨hw, fun env henv => ?_⟩
    obtain ⟨a, ha, hat⟩ := (hl _ _ hl').2 env henv
    obtain ⟨b, hb, hbt⟩ := (hr _ _ hr').2 env henv
    exact ⟨.bool (decide (a = b)), by simp [eval, ha, hb, evalBin], .bool⟩
  case ne =>
    obtain ⟨tl, hl', h⟩ := bind_ok h
    obtain ⟨tr, hr', h⟩ := bind_ok h
    obtain ⟨rfl, hw⟩ := agree_ok h
    refine ⟨hw, fun env henv => ?_⟩
    obtain ⟨a, ha, hat⟩ := (hl _ _ hl').2 env henv
    obtain ⟨b, hb, hbt⟩ := (hr _ _ hr').2 env henv
    exact ⟨.bool (decide (a ≠ b)), by simp [eval, ha, hb, evalBin], .bool⟩
  all_goals
    try (split at h <;> first | (rename_i s heq; exact scalar heq h) | skip)
    first
    | (-- Arithmetic and comparison: the left operand is an `Int`, whichever way its type was found.
       obtain ⟨tl, hl0, h⟩ := bind_ok h
       obtain ⟨ex, hl', rfl⟩ : ∃ ex, typeOf ctx ex l = .ok tl ∧ tl = .int := by
         rcases leftInt_ok hl0 with ⟨hf, rfl⟩ | hag
         · exact ⟨none, hf, rfl⟩
         · exact ⟨some .int, hag, (hl _ _ hag).1 _ rfl⟩
       obtain ⟨tr, hr', h⟩ := bind_ok h
       obtain ⟨rfl, hw⟩ := agree_ok h
       have htr := (hr _ _ hr').1 _ rfl
       subst htr
       refine ⟨hw, fun env henv => ?_⟩
       obtain ⟨a, ha, hat⟩ := (hl _ _ hl').2 env henv
       obtain ⟨b, hb, hbt⟩ := (hr _ _ hr').2 env henv
       obtain ⟨x, rfl⟩ := int_inv hat
       obtain ⟨y, rfl⟩ := int_inv hbt
       simp only [eval, ha, hb, evalBin]
       first | exact ⟨_, rfl, .int⟩ | exact ⟨_, rfl, .bool⟩)
    | (obtain ⟨tl, hl', h⟩ := bind_ok h
       obtain ⟨tr, hr', h⟩ := bind_ok h
       obtain ⟨rfl, hw⟩ := agree_ok h
       have htl := (hl _ _ hl').1 _ rfl
       subst htl
       have htr := (hr _ _ hr').1 _ rfl
       subst htr
       refine ⟨hw, fun env henv => ?_⟩
       obtain ⟨a, ha, hat⟩ := (hl _ _ hl').2 env henv
       obtain ⟨b, hb, hbt⟩ := (hr _ _ hr').2 env henv
       obtain ⟨x, rfl⟩ := bool_inv hat
       obtain ⟨y, rfl⟩ := bool_inv hbt
       simp only [eval, ha, hb, evalBin]
       exact ⟨_, rfl, .bool⟩)

theorem listOp_sound {ctx : Ctx} {expect : Option Ty} {xs body : Expr} {x : String} {op : ListOp} {t : Ty}
    (hxs : ∀ ex t, typeOf ctx ex xs = .ok t → Sound wd ctx ex xs t)
    (hbody : ∀ ctx' ex t, typeOf ctx' ex body = .ok t → Sound wd ctx' ex body t)
    (h : typeOf ctx expect (.listOp op xs x body) = .ok t) : Sound wd ctx expect (.listOp op xs x body) t := by
  simp only [typeOf] at h
  obtain ⟨tx, hx, h⟩ := bind_ok h
  split at h
  · rename_i et
    cases op <;> simp only at h
    case map =>
      obtain ⟨bt, hb, h⟩ := bind_ok h
      obtain ⟨rfl, hw⟩ := agree_ok h
      refine ⟨hw, fun env henv => ?_⟩
      obtain ⟨v, hv, hvt⟩ := (hxs _ _ hx).2 env henv
      obtain ⟨vs, rfl, hvs⟩ := list_inv hvt
      obtain ⟨ws, hws, hwst⟩ := mapVals_sound (f := fun v => eval wd ((x, v) :: env) body)
        (fun v hv => (hbody _ _ _ hb).2 _ (env_extend henv hv)) vs hvs
      exact ⟨.list ws, by simp [eval, hv, hws], .list hwst⟩
    case filter =>
      obtain ⟨bt, hb, h⟩ := bind_ok h
      obtain ⟨rfl, hw⟩ := agree_ok h
      have hbt := (hbody _ _ _ hb).1 _ rfl
      subst hbt
      refine ⟨hw, fun env henv => ?_⟩
      obtain ⟨v, hv, hvt⟩ := (hxs _ _ hx).2 env henv
      obtain ⟨vs, rfl, hvs⟩ := list_inv hvt
      obtain ⟨ws, hws, hwst⟩ := filterVals_sound (f := fun v => eval wd ((x, v) :: env) body)
        (fun v hv => (hbody _ _ _ hb).2 _ (env_extend henv hv)) vs hvs
      exact ⟨.list ws, by simp [eval, hv, hws], .list hwst⟩
    case all =>
      obtain ⟨bt, hb, h⟩ := bind_ok h
      obtain ⟨rfl, hw⟩ := agree_ok h
      have hbt := (hbody _ _ _ hb).1 _ rfl
      subst hbt
      refine ⟨hw, fun env henv => ?_⟩
      obtain ⟨v, hv, hvt⟩ := (hxs _ _ hx).2 env henv
      obtain ⟨vs, rfl, hvs⟩ := list_inv hvt
      obtain ⟨b, hb'⟩ := allVals_sound (f := fun v => eval wd ((x, v) :: env) body)
        (fun v hv => (hbody _ _ _ hb).2 _ (env_extend henv hv)) vs hvs
      exact ⟨.bool b, by simp [eval, hv, hb'], .bool⟩
    case any =>
      obtain ⟨bt, hb, h⟩ := bind_ok h
      obtain ⟨rfl, hw⟩ := agree_ok h
      have hbt := (hbody _ _ _ hb).1 _ rfl
      subst hbt
      refine ⟨hw, fun env henv => ?_⟩
      obtain ⟨v, hv, hvt⟩ := (hxs _ _ hx).2 env henv
      obtain ⟨vs, rfl, hvs⟩ := list_inv hvt
      obtain ⟨b, hb'⟩ := anyVals_sound (f := fun v => eval wd ((x, v) :: env) body)
        (fun v hv => (hbody _ _ _ hb).2 _ (env_extend henv hv)) vs hvs
      exact ⟨.bool b, by simp [eval, hv, hb'], .bool⟩
    case sortBy =>
      obtain ⟨kt, hb, h⟩ := bind_ok h
      split at h
      · rename_i hkt
        obtain ⟨rfl, hw⟩ := agree_ok h
        refine ⟨hw, fun env henv => ?_⟩
        obtain ⟨v, hv, hvt⟩ := (hxs _ _ hx).2 env henv
        obtain ⟨vs, rfl, hvs⟩ := list_inv hvt
        obtain ⟨keys, hkeys, hkeyst⟩ := mapVals_sound (f := fun v => eval wd ((x, v) :: env) body)
          (fun v hv => (hbody _ _ _ hb).2 _ (env_extend henv hv)) vs hvs
        exact ⟨Value.listOf (sortByKeys keys vs.toList), by simp [eval, hv, hkeys],
          listOf_has fun w hw => toList_have hvs w (mem_sortedPairs _ hw)⟩
      · bad h
  · bad h

mutual
theorem sound_expr [wd.Fits] : ∀ (e : Expr) (ctx : Ctx) (expect : Option Ty) (t : Ty),
    typeOf ctx expect e = .ok t → Sound wd ctx expect e t
  | .lit v, ctx, expect, t, h => by
    cases v <;> simp only [typeOf] at h
    · obtain ⟨rfl, hw⟩ := agree_ok h; exact ⟨hw, fun _ _ => ⟨_, rfl, .bool⟩⟩
    · split at h
      · split at h
        · rename_i hh
          simp [pure, Except.pure] at h
          subst h
          simp at hh
          exact ⟨fun w hw => by simp at hw; exact hw, fun _ _ => ⟨_, rfl, .scalar hh.2⟩⟩
        · split at h
          · bad h
          · obtain ⟨rfl, hw⟩ := agree_ok h; exact ⟨hw, fun _ _ => ⟨_, rfl, .int⟩⟩
      · obtain ⟨rfl, hw⟩ := agree_ok h; exact ⟨hw, fun _ _ => ⟨_, rfl, .int⟩⟩
    · obtain ⟨rfl, hw⟩ := agree_ok h; exact ⟨hw, fun _ _ => ⟨_, rfl, .text⟩⟩
    all_goals bad h
  | .scalar s v, ctx, expect, t, h => by
    simp only [typeOf] at h
    split at h
    · rename_i hh
      obtain ⟨rfl, hw⟩ := agree_ok h
      exact ⟨hw, fun _ _ => ⟨_, rfl, .scalar hh⟩⟩
    · bad h
  | .var x, ctx, expect, t, h => by
    simp only [typeOf] at h
    split at h
    · rename_i t0 hl
      obtain ⟨rfl, hw⟩ := agree_ok h
      exact ⟨hw, fun env henv => by simpa [eval] using henv x _ hl⟩
    · bad h
  | .field e f, ctx, expect, t, h => by
    simp only [typeOf] at h
    obtain ⟨te, he, h⟩ := bind_ok h
    split at h
    · rename_i fs
      split at h
      · rename_i ft hf
        obtain ⟨rfl, hw⟩ := agree_ok h
        refine ⟨hw, fun env henv => ?_⟩
        obtain ⟨v, hv, hvt⟩ := (sound_expr e ctx none _ he).2 env henv
        obtain ⟨vs, rfl, hvs⟩ := record_inv hvt
        obtain ⟨fv, hfv, hfvt⟩ := find_field vs fs f _ hvs hf
        exact ⟨fv, by simp [eval, hv, hfv], hfvt⟩
      · bad h
    · bad h
  | .record efs, ctx, expect, t, h => by
    simp only [typeOf] at h
    obtain ⟨fs, hfs, h⟩ := bind_ok h
    obtain ⟨rfl, hw⟩ := agree_ok h
    refine ⟨hw, fun env henv => ?_⟩
    obtain ⟨vs, hvs, hvst⟩ := sound_fields efs ctx _ fs hfs env henv
    exact ⟨.record vs, by simp [eval, hvs], .record hvst⟩
  | .tag n p, ctx, expect, t, h => by
    simp only [typeOf] at h
    split at h
    · rename_i cs
      split at h
      · rename_i ct hf
        obtain ⟨pt, hp, h⟩ := bind_ok h
        bad h
        subst h
        have hpt : pt = ct := (sound_expr p ctx (some ct) pt hp).1 ct rfl
        subst hpt
        refine ⟨fun w hw => by simpa using hw, fun env henv => ?_⟩
        obtain ⟨v, hv, hvt⟩ := (sound_expr p ctx _ _ hp).2 env henv
        exact ⟨.tag n v, by simp [eval, hv], .tag hf hvt⟩
      · bad h
    · bad h
    · bad h
  | .ite c a b, ctx, expect, t, h => by
    simp only [typeOf] at h
    obtain ⟨tc, hc, h⟩ := bind_ok h
    obtain ⟨tt, ha, h⟩ := bind_ok h
    obtain ⟨te, hb, h⟩ := bind_ok h
    bad h
    subst h
    have htc : tc = .bool := (sound_expr c ctx _ _ hc).1 _ rfl
    subst htc
    have hte : te = tt := (sound_expr b ctx _ _ hb).1 _ rfl
    subst hte
    refine ⟨(sound_expr a ctx _ _ ha).1, fun env henv => ?_⟩
    obtain ⟨vc, hvc, hvct⟩ := (sound_expr c ctx _ _ hc).2 env henv
    obtain ⟨bv, rfl⟩ := bool_inv hvct
    cases bv
    · obtain ⟨v, hv, hvt⟩ := (sound_expr b ctx _ _ hb).2 env henv
      exact ⟨v, by simp [eval, hvc, hv], hvt⟩
    · obtain ⟨v, hv, hvt⟩ := (sound_expr a ctx _ _ ha).2 env henv
      exact ⟨v, by simp [eval, hvc, hv], hvt⟩
  | .matchOn e arms, ctx, expect, t, h => by
    simp only [typeOf] at h
    obtain ⟨te, he, h⟩ := bind_ok h
    split at h
    · rename_i cs
      split at h
      · bad h
      · split at h
        · rename_i hall
          obtain ⟨ot, harms, h⟩ := bind_ok h
          obtain ⟨hexp, hrun⟩ := sound_arms arms ctx cs expect ot harms
          have covered : ∀ env, EnvHasType env ctx →
              ∃ n p ct, eval wd env e = some (.tag n p) ∧ cs.find? n = some ct ∧ HasType p ct ∧ n ∈ arms.tags := by
            intro env henv
            obtain ⟨v, hv, hvt⟩ := (sound_expr e ctx none _ he).2 env henv
            obtain ⟨n, p, ct, rfl, hf, hp⟩ := union_inv hvt
            have hmem : n ∈ cs.names := find_names cs n ct hf
            have := List.all_eq_true.mp hall n hmem
            exact ⟨n, p, ct, hv, hf, hp, by simpa using this⟩
          split at h
          · bad h
            subst h
            refine ⟨fun w hw => hexp w hw _ rfl, fun env henv => ?_⟩
            obtain ⟨n, p, ct, hv, hf, hp, hn⟩ := covered env henv
            obtain ⟨t', r, ht', hr, hrt⟩ := hrun env n ct p henv hf hp hn
            simp at ht'
            subst ht'
            exact ⟨r, by simp [eval, hv, hr], hrt⟩
          · split at h
            · bad h
              subst h
              refine ⟨fun w hw => by simpa using hw, fun env henv => ?_⟩
              obtain ⟨n, p, ct, hv, hf, hp, hn⟩ := covered env henv
              obtain ⟨t', r, ht', _, _⟩ := hrun env n ct p henv hf hp hn
              simp at ht'
            · bad h
        · bad h
    · bad h
  | .letIn x e body, ctx, expect, t, h => by
    simp only [typeOf] at h
    obtain ⟨te, he, h⟩ := bind_ok h
    refine ⟨(sound_expr body _ _ _ h).1, fun env henv => ?_⟩
    obtain ⟨v, hv, hvt⟩ := (sound_expr e ctx _ _ he).2 env henv
    obtain ⟨r, hr, hrt⟩ := (sound_expr body _ _ _ h).2 _ (env_extend henv hvt)
    exact ⟨r, by simp [eval, hv, hr], hrt⟩
  | .bin op l r, ctx, expect, t, h =>
    bin_sound (fun ex t => sound_expr l ctx ex t) (fun ex t => sound_expr r ctx ex t) h
  | .not e, ctx, expect, t, h => by
    simp only [typeOf] at h
    obtain ⟨te, he, h⟩ := bind_ok h
    obtain ⟨rfl, hw⟩ := agree_ok h
    have hte : te = .bool := (sound_expr e ctx _ _ he).1 _ rfl
    subst hte
    refine ⟨hw, fun env henv => ?_⟩
    obtain ⟨v, hv, hvt⟩ := (sound_expr e ctx _ _ he).2 env henv
    obtain ⟨b, rfl⟩ := bool_inv hvt
    exact ⟨.bool (!b), by simp [eval, hv], .bool⟩
  | .listOp op xs x body, ctx, expect, t, h =>
    listOp_sound (fun ex t => sound_expr xs ctx ex t) (fun ctx' ex t => sound_expr body ctx' ex t) h
  | .length xs, ctx, expect, t, h => by
    simp only [typeOf] at h
    obtain ⟨tx, hx, h⟩ := bind_ok h
    split at h
    · obtain ⟨rfl, hw⟩ := agree_ok h
      refine ⟨hw, fun env henv => ?_⟩
      obtain ⟨v, hv, hvt⟩ := (sound_expr xs ctx _ _ hx).2 env henv
      obtain ⟨vs, rfl, _⟩ := list_inv hvt
      exact ⟨.int vs.length, by simp [eval, hv], .int⟩
    · bad h
  | .fold xs init acc x body, ctx, expect, t, h => by
    simp only [typeOf] at h
    obtain ⟨tx, hx, h⟩ := bind_ok h
    split at h
    · rename_i et
      obtain ⟨ti, hi, h⟩ := bind_ok h
      obtain ⟨tb, hb, h⟩ := bind_ok h
      bad h
      subst h
      have htb : tb = ti := (sound_expr body _ _ _ hb).1 _ rfl
      subst htb
      refine ⟨(sound_expr init _ _ _ hi).1, fun env henv => ?_⟩
      obtain ⟨v, hv, hvt⟩ := (sound_expr xs ctx _ _ hx).2 env henv
      obtain ⟨vs, rfl, hvs⟩ := list_inv hvt
      obtain ⟨iv, hiv, hivt⟩ := (sound_expr init ctx _ _ hi).2 env henv
      obtain ⟨r, hr, hrt⟩ := foldVals_sound (f := fun a v => eval wd ((x, v) :: (acc, a) :: env) body)
        (fun a v ha hv => (sound_expr body _ _ _ hb).2 _ (env_extend (env_extend henv ha) hv)) vs iv hvs hivt
      exact ⟨r, by simp [eval, hv, hiv, hr], hrt⟩
    · bad h
  | .listLit es, ctx, expect, t, h => by
    unfold typeOf at h
    split at h
    · rename_i et
      obtain ⟨u, hel, h⟩ := bind_ok h
      bad h
      subst h
      refine ⟨fun w hw => by simpa using hw, fun env henv => ?_⟩
      obtain ⟨vs, hvs, hvst⟩ := sound_elems es ctx et hel env henv
      exact ⟨.list vs, by simp [eval, hvs], .list hvst⟩
    · bad h
    · split at h
      · bad h
      · rename_i e rest
        obtain ⟨et, he, h⟩ := bind_ok h
        obtain ⟨u, hrest, h⟩ := bind_ok h
        bad h
        subst h
        refine ⟨fun w hw => by simp at hw, fun env henv => ?_⟩
        obtain ⟨v, hv, hvt⟩ := (sound_expr e ctx _ _ he).2 env henv
        obtain ⟨vs, hvs, hvst⟩ := sound_elems rest ctx et hrest env henv
        exact ⟨.list (.cons v vs), by simp [eval, evalList, hv, hvs], .list (.cons hvt hvst)⟩
  | .call op args, ctx, expect, t, h => by
    simp only [typeOf] at h
    obtain ⟨ts, hts, h⟩ := bind_ok h
    obtain ⟨t', hsig, h⟩ := bind_ok h
    obtain ⟨rfl, hw⟩ := agree_ok h
    refine ⟨hw, fun env henv => ?_⟩
    obtain ⟨vs, hvs, hvst⟩ := sound_args args ctx op expect [] ts (mapError_ok hts) env henv
    obtain ⟨v, hv, hvt⟩ := Op.sound hsig hvst
    exact ⟨v, by simp [eval, hvs, hv], hvt⟩
  | .provided name params res args, ctx, expect, t, h => by
    simp only [typeOf] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · obtain ⟨_, hps, h⟩ := bind_ok h
      split at h
      · obtain ⟨rfl, hw⟩ := agree_ok h
        rename_i hres
        refine ⟨hw, fun env henv => ?_⟩
        obtain ⟨vs, hvs, hvst⟩ := sound_params args ctx params (mapError_ok hps) env henv
        obtain ⟨v, hv, hvt⟩ := World.Fits.answers (w := wd) name params t vs.toList hvst hres
        exact ⟨v, by simp [eval, hvs, hv], hvt⟩
      · bad h
theorem sound_params [wd.Fits] : ∀ (es : Exprs) (ctx : Ctx) (params : Fields),
    typeParams ctx params es = .ok () →
    ∀ env, EnvHasType env ctx → ∃ vs, evalList wd env es = some vs ∧ ParamsHave vs.toList params
  | .nil, ctx, .nil, _ => fun _ _ => ⟨.nil, rfl, .nil⟩
  | .nil, ctx, .cons _ _ _, h => by simp only [typeParams] at h; bad h
  | .cons e rest, ctx, .nil, h => by simp only [typeParams] at h; bad h
  | .cons e rest, ctx, .cons n t ps, h => by
    simp only [typeParams] at h
    obtain ⟨t', ht, hrest⟩ := bind_ok h
    have htt : t' = t := (sound_expr e ctx _ _ ht).1 _ rfl
    subst htt
    intro env henv
    obtain ⟨v, hv, hvt⟩ := (sound_expr e ctx _ _ ht).2 env henv
    obtain ⟨vs, hvs, hvst⟩ := sound_params rest ctx ps hrest env henv
    exact ⟨.cons v vs, by simp [evalList, hv, hvs], by simpa [Values.toList] using .cons hvt hvst⟩
theorem sound_args [wd.Fits] : ∀ (es : Exprs) (ctx : Ctx) (op : Op) (expect : Option Ty) (before ts : List Ty),
    typeArgs ctx op expect before es = .ok ts →
    ∀ env, EnvHasType env ctx → ∃ vs, evalList wd env es = some vs ∧ ArgsHave vs.toList ts
  | .nil, ctx, op, expect, before, ts, h => by
    simp only [typeArgs] at h
    bad h
    subst h
    exact fun _ _ => ⟨.nil, rfl, .nil⟩
  | .cons e rest, ctx, op, expect, before, ts, h => by
    simp only [typeArgs] at h
    obtain ⟨t, ht, h⟩ := bind_ok h
    obtain ⟨ts', hts, h⟩ := bind_ok h
    bad h
    subst h
    intro env henv
    obtain ⟨v, hv, hvt⟩ := (sound_expr e ctx _ _ ht).2 env henv
    obtain ⟨vs, hvs, hvst⟩ := sound_args rest ctx op expect _ ts' hts env henv
    exact ⟨.cons v vs, by simp [evalList, hv, hvs], .cons hvt hvst⟩
theorem sound_fields [wd.Fits] : ∀ (efs : EFields) (ctx : Ctx) (hint : Fields) (fs : Fields),
    typeFields ctx hint efs = .ok fs →
    ∀ env, EnvHasType env ctx → ∃ vs, evalFields wd env efs = some vs ∧ FieldsHave vs fs
  | .nil, ctx, hint, fs, h => by
    simp only [typeFields] at h
    bad h
    subst h
    exact fun _ _ => ⟨.nil, rfl, .nil⟩
  | .cons n e rest, ctx, hint, fs, h => by
    simp only [typeFields] at h
    obtain ⟨t, ht, h⟩ := bind_ok h
    obtain ⟨ts, hts, h⟩ := bind_ok h
    bad h
    subst h
    intro env henv
    obtain ⟨v, hv, hvt⟩ := (sound_expr e ctx _ _ ht).2 env henv
    obtain ⟨vs, hvs, hvst⟩ := sound_fields rest ctx hint ts hts env henv
    exact ⟨.cons n v vs, by simp [evalFields, hv, hvs], .cons hvt hvst⟩
theorem sound_elems [wd.Fits] : ∀ (es : Exprs) (ctx : Ctx) (et : Ty),
    typeElems ctx et es = .ok () →
    ∀ env, EnvHasType env ctx → ∃ vs, evalList wd env es = some vs ∧ AllHave vs et
  | .nil, ctx, et, h => fun _ _ => ⟨.nil, rfl, .nil⟩
  | .cons e rest, ctx, et, h => by
    simp only [typeElems] at h
    obtain ⟨t, ht, h⟩ := bind_ok h
    have hte : t = et := (sound_expr e ctx _ _ ht).1 _ rfl
    subst hte
    intro env henv
    obtain ⟨v, hv, hvt⟩ := (sound_expr e ctx _ _ ht).2 env henv
    obtain ⟨vs, hvs, hvst⟩ := sound_elems rest ctx t h env henv
    exact ⟨.cons v vs, by simp [evalList, hv, hvs], .cons hvt hvst⟩
theorem sound_arms [wd.Fits] : ∀ (arms : Arms) (ctx : Ctx) (cs : Fields) (expect : Option Ty) (ot : Option Ty),
    typeArms ctx cs expect arms = .ok ot →
    (∀ w, expect = some w → ∀ t, ot = some t → t = w) ∧
    ∀ env n ct p, EnvHasType env ctx → cs.find? n = some ct → HasType p ct → n ∈ arms.tags →
      ∃ t v, ot = some t ∧ evalArms wd env n p arms = some v ∧ HasType v t
  | .nil, ctx, cs, expect, ot, h => by
    simp only [typeArms] at h
    bad h
    subst h
    exact ⟨fun _ _ _ ht => by simp at ht, fun _ _ _ _ _ _ _ hn => by simp [Arms.tags] at hn⟩
  | .cons tag x body rest, ctx, cs, expect, ot, h => by
    simp only [typeArms] at h
    split at h
    · bad h
    · rename_i ct0 hfind
      obtain ⟨t1, hb, h⟩ := bind_ok h
      obtain ⟨o2, hrest, h⟩ := bind_ok h
      bad h
      subst h
      obtain ⟨hexp2, hrun2⟩ := sound_arms rest ctx cs (some t1) o2 hrest
      refine ⟨fun w hw t ht => ?_, ?_⟩
      · simp at ht
        subst ht
        exact (sound_expr body _ _ _ hb).1 w hw
      · intro env n ct p henv hf hp hn
        simp only [evalArms]
        by_cases htn : tag = n
        · subst htn
          have hct : ct0 = ct := by simpa [hfind] using hf
          subst hct
          obtain ⟨v, hv, hvt⟩ := (sound_expr body _ _ _ hb).2 _ (env_extend henv hp)
          exact ⟨t1, v, rfl, by simp [hv], hvt⟩
        · have hn' : n ∈ rest.tags := by
            simp only [Arms.tags, List.mem_cons] at hn
            rcases hn with hn | hn
            · exact absurd hn.symm htn
            · exact hn
          obtain ⟨t2, v, ht2, hv, hvt⟩ := hrun2 env n ct p henv hf hp hn'
          have h21 : t2 = t1 := hexp2 t1 rfl t2 ht2
          subst h21
          exact ⟨t2, v, rfl, by simp [htn, hv], hvt⟩
end

/-- Theorem 1. A well-typed expression is never stuck, and its value has its type, in every world that answers
within each provided interface's signature. -/
theorem eval_sound [wd.Fits] {ctx : Ctx} {env : Env} {e : Expr} {expect : Option Ty} {t : Ty} :
    typeOf ctx expect e = .ok t → EnvHasType env ctx → ∃ v, eval wd env e = some v ∧ HasType v t :=
  fun h henv => (sound_expr e ctx expect t h).2 env henv

end Flow
