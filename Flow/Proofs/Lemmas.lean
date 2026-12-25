import Flow.Goal
import Flow.Proofs.Decimal
import Flow.Theorems.Soundness
import Flow.Theorems.Text
import Flow.Theorems.Order
/-!
Lemmas for proving a goal. The first group takes a typed value apart. The second says what the list operations
give, in terms of Lean's own lists. `flow_intro` and `flow_eval` use them.
-/
namespace Flow

variable {wd : World}

theorem hasType_bool {v : Value} : HasType v .bool ↔ ∃ b, v = .bool b :=
  ⟨bool_inv, fun ⟨_, h⟩ => h ▸ .bool⟩
theorem hasType_int {v : Value} : HasType v .int ↔ ∃ i, v = .int i :=
  ⟨int_inv, fun ⟨_, h⟩ => h ▸ .int⟩
theorem hasType_text {v : Value} : HasType v .text ↔ ∃ s, v = .text s :=
  ⟨text_inv, fun ⟨_, h⟩ => h ▸ .text⟩
theorem hasType_opaque {v : Value} : HasType v .opaque ↔ ∃ j, v = .opaque j :=
  ⟨fun h => by cases h; exact ⟨_, rfl⟩, fun ⟨_, h⟩ => h ▸ .opaque⟩
theorem hasType_list {v : Value} {t : Ty} : HasType v (.list t) ↔ ∃ vs, v = .list vs ∧ AllHave vs t :=
  ⟨list_inv, fun ⟨_, h, ha⟩ => h ▸ .list ha⟩
theorem hasType_unit {v : Value} : HasType v (.record .nil) ↔ v = .record .nil :=
  ⟨fun h => by cases h with | record h => cases h; rfl, fun h => h ▸ .record .nil⟩
theorem hasType_record {v : Value} {n : String} {t : Ty} {ts : Fields} :
    HasType v (.record (.cons n t ts)) ↔
      ∃ x rest, v = .record (.cons n x rest) ∧ HasType x t ∧ HasType (.record rest) (.record ts) :=
  ⟨fun h => by
    cases h with | record h => cases h with | cons hx hr => exact ⟨_, _, rfl, hx, .record hr⟩,
   fun ⟨_, _, h, hx, hr⟩ => by
    subst h
    cases hr with | record hr => exact .record (.cons hx hr)⟩
/-- A value of a known case: its payload has the case's type. -/
theorem hasType_tag {n : String} {p : Value} {cs : Fields} :
    HasType (.tag n p) (.union cs) ↔ ∃ ct, cs.find? n = some ct ∧ HasType p ct :=
  ⟨fun h => by cases h with | tag hf hp => exact ⟨_, hf, hp⟩, fun ⟨_, hf, hp⟩ => .tag hf hp⟩
/-- A value of a union is one of its cases. Not used by `flow_intro`: take it apart with `cases` where the proof
needs to. -/
theorem hasType_union {v : Value} {cs : Fields} :
    HasType v (.union cs) ↔ ∃ n p ct, v = .tag n p ∧ cs.find? n = some ct ∧ HasType p ct :=
  ⟨fun h => by cases h with | tag hf hp => exact ⟨_, _, _, rfl, hf, hp⟩, fun ⟨_, _, _, h, hf, hp⟩ => h ▸ .tag hf hp⟩

theorem allHave_mem : ∀ (vs : Values) (t : Ty), AllHave vs t → ∀ v ∈ vs.toList, HasType v t
  | .nil, _, _, _, h => by simp [Values.toList] at h
  | .cons v rest, t, h, w, hw => by
    cases h with | cons hv hr =>
    simp only [Values.toList, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hv
    · exact allHave_mem rest t hr w hw

theorem allHave_of_mem : ∀ (vs : Values) (t : Ty), (∀ v ∈ vs.toList, HasType v t) → AllHave vs t
  | .nil, _, _ => .nil
  | .cons v rest, t, h =>
    .cons (h v (by simp [Values.toList])) (allHave_of_mem rest t (fun w hw => h w (by simp [Values.toList, hw])))

theorem allHave_iff {vs : Values} {t : Ty} : AllHave vs t ↔ ∀ v ∈ vs.toList, HasType v t :=
  ⟨allHave_mem vs t, allHave_of_mem vs t⟩

/-- Whether evaluating gave a Bool. -/
def isBool : Option Value → Bool
  | some (.bool _) => true
  | _ => false

@[simp] theorem isBool_bool {b : Bool} : isBool (some (.bool b)) = true := rfl
@[simp] theorem isBool_none : isBool none = false := rfl

@[simp] theorem beq_bool_true {b : Bool} : (Value.bool b == Value.bool true) = b := by
  cases b <;> simp

theorem any_step (x : Option Value) (allR anyR : Bool) :
    (match x, (if allR = true then some anyR else none) with
      | some (.bool b), some bs => some (b || bs)
      | _, _ => none)
      = if (isBool x && allR) = true then some ((x == some (.bool true)) || anyR) else none := by
  rcases x with _ | (b | _ | _ | _ | _ | _ | _) <;> cases allR <;> simp [isBool] <;> cases b <;> simp

theorem all_step (x : Option Value) (allR allT : Bool) :
    (match x, (if allR = true then some allT else none) with
      | some (.bool b), some bs => some (b && bs)
      | _, _ => none)
      = if (isBool x && allR) = true then some ((x == some (.bool true)) && allT) else none := by
  rcases x with _ | (b | _ | _ | _ | _ | _ | _) <;> cases allR <;> simp [isBool] <;> cases b <;> simp

/-- `any` over a list: stuck unless the body gives a Bool for every element. -/
theorem anyVals_eq (f : Value → Option Value) : ∀ (vs : Values),
    anyVals f vs = if vs.toList.all (fun v => isBool (f v)) then some (vs.toList.any (fun v => f v == some (.bool true)))
      else none
  | .nil => by simp [anyVals, Values.toList]
  | .cons v rest => by
    simp only [anyVals, anyVals_eq f rest, Values.toList, List.all_cons, List.any_cons]
    exact any_step _ _ _

/-- `all` over a list: stuck unless the body gives a Bool for every element. -/
theorem allVals_eq (f : Value → Option Value) : ∀ (vs : Values),
    allVals f vs = if vs.toList.all (fun v => isBool (f v)) then some (vs.toList.all (fun v => f v == some (.bool true)))
      else none
  | .nil => by simp [allVals, Values.toList]
  | .cons v rest => by
    simp only [allVals, allVals_eq f rest, Values.toList, List.all_cons]
    exact all_step _ _ _

theorem length_eq : ∀ (vs : Values), vs.length = vs.toList.length
  | .nil => rfl
  | .cons _ rest => by simp [Values.length, Values.toList, length_eq rest]

end Flow

namespace Flow

/-- A counterexample the search finds is one: the goal doesn't hold. So `refuted` is never wrong. -/
theorem fails_refutes {g : Goal} {i o : Value} (hi : HasType i g.inTy) (ho : g.source.gives wd i o)
    (h : g.fails wd i o = some true) : ¬ g.HoldsIn wd := by
  intro hh
  cases g with
  | guards inTy s tag gs =>
    cases o <;> simp [Goal.fails] at h
    obtain ⟨rfl, hne⟩ := h
    exact hne (hh i _ hi ho)
  | never inTy s tag guard =>
    cases o <;> simp [Goal.fails] at h
    obtain ⟨rfl, ht⟩ := h
    have := hh i _ hi ho
    simp [ht] at this
  | gather inTy s =>
    cases o <;> simp [Goal.fails] at h
    obtain ⟨hf, rfl⟩ := h
    exact hh i _ hi hf ho
  | ensures inTy s ens =>
    simp [Goal.fails] at h
    have := hh i o hi ho
    simp [h] at this

end Flow

namespace Flow

/-- A fold keeps an invariant. `I done a` says what holds of the value so far, `a`, once the elements `done` have
been folded in. It holds at the start, and each step keeps it, so it holds of the result with every element done. -/
theorem foldVals_invariant {f : Value → Value → Option Value} (I : List Value → Value → Prop) :
    ∀ (vs : Values) (done : List Value) (init r : Value), I done init →
      (∀ done a v a', v ∈ vs.toList → I done a → f a v = some a' → I (done ++ [v]) a') →
      foldVals f init vs = some r → I (done ++ vs.toList) r
  | .nil, done, init, r, h0, _, h => by
    simp only [foldVals, Option.some.injEq] at h
    subst h
    simpa [Values.toList] using h0
  | .cons v rest, done, init, r, h0, hstep, h => by
    simp only [foldVals] at h
    split at h
    · next a' ha' =>
      have := foldVals_invariant I rest (done ++ [v]) a' r (hstep done init v a' (by simp [Values.toList]) h0 ha')
        (fun d a w a'' hw => hstep d a w a'' (by simp [Values.toList, hw])) h
      simpa [Values.toList] using this
    · simp at h

end Flow

namespace Flow

/-- What a fitting world answers a call: some value, of the result type. -/
theorem World.fits_call {w : World} [w.Fits] {name : String} {params : Fields} {res : Ty} {args : List Value}
    (hargs : ParamsHave args params) (hres : res.inhabited = true) :
    ∃ v, w name params res args = some v ∧ HasType v res :=
  World.Fits.answers name params res args hargs hres

/-- The type of an answer the world gave: the interface's result type. -/
theorem World.fits_answer {w : World} [w.Fits] {name : String} {params : Fields} {res : Ty} {args : List Value}
    {v : Value} (hargs : ParamsHave args params) (hres : res.inhabited = true) (hv : w name params res args = some v) :
    HasType v res := by
  obtain ⟨v', hv', ht⟩ := World.fits_call (w := w) (name := name) hargs hres
  rw [hv] at hv'
  exact Option.some.inj hv' ▸ ht

/-- What a contract says of an answer: the contract is true of it, with the arguments under their names. -/
theorem World.meets_call {w : World} {c : Contract} (h : w.Meets c) {args : List Value} {v : Value}
    (hargs : ParamsHave args c.params) (hv : w c.name c.params c.res args = some v) :
    givesTrue w (("out", v) :: bindParams c.params args) c.ens = true :=
  h args v hargs hv

/-- What a call of a provided interface evaluates to, one step at a time: its arguments gave `vs`, and the world
answered `r` for them. -/
theorem eval_provided_some {env : Env} {name : String} {params : Fields} {res : Ty} {args : Exprs} {r : Value}
    (h : eval wd env (.provided name params res args) = some r) :
    ∃ vs, evalList wd env args = some vs ∧ wd name params res vs.toList = some r := by
  simp only [eval] at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · simp at h

/-- What a case evaluates to, one step at a time: the payload gave `p`, and the case is `n` of it. -/
theorem eval_tag_some {env : Env} {n : String} {e : Expr} {o : Value} (h : eval wd env (.tag n e) = some o) :
    ∃ p, eval wd env e = some p ∧ o = .tag n p := by
  simp only [eval, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p, hp, rfl⟩

/-- An `if` whose condition is false is its `else`. -/
theorem eval_ite_false {env : Env} {c t e : Expr} (hc : eval wd env c = some (.bool false)) :
    eval wd env (.ite c t e) = eval wd env e := by
  simp only [eval, hc]

/-- An `if` whose condition is true is its `then`. -/
theorem eval_ite_true {env : Env} {c t e : Expr} (hc : eval wd env c = some (.bool true)) :
    eval wd env (.ite c t e) = eval wd env t := by
  simp only [eval, hc]

/-- What a record evaluates to, one step at a time: its fields gave `fs`. -/
theorem eval_record_some {env : Env} {efs : EFields} {r : Value} (h : eval wd env (.record efs) = some r) :
    ∃ fs, evalFields wd env efs = some fs ∧ r = .record fs := by
  simp only [eval, Option.map_eq_some_iff] at h
  obtain ⟨fs, hfs, rfl⟩ := h
  exact ⟨fs, hfs, rfl⟩

/-- A record's first field gave `v` and the rest gave `vs`. -/
theorem evalFields_cons_some {env : Env} {n : String} {e : Expr} {rest : EFields} {fs : VFields}
    (h : evalFields wd env (.cons n e rest) = some fs) :
    ∃ v vs, eval wd env e = some v ∧ evalFields wd env rest = some vs ∧ fs = .cons n v vs := by
  simp only [evalFields] at h
  split at h
  · next v vs hv hvs =>
    simp only [Option.some.injEq] at h
    exact ⟨v, vs, hv, hvs, h.symm⟩
  · simp at h

/-- What a call evaluates to, one step at a time: its arguments gave `vs`, and the operation gave `r` of them. -/
theorem eval_call_some {env : Env} {op : Op} {args : Exprs} {r : Value} (h : eval wd env (.call op args) = some r) :
    ∃ vs, evalList wd env args = some vs ∧ op.run vs.toList = some r := by
  simp only [eval] at h
  split at h
  · next vs hvs => exact ⟨vs, hvs, h⟩
  · simp at h

/-- A call's first argument gave `v` and the rest gave `ws`. -/
theorem evalList_cons_some {env : Env} {e : Expr} {rest : Exprs} {vs : Values}
    (h : evalList wd env (.cons e rest) = some vs) :
    ∃ v ws, eval wd env e = some v ∧ evalList wd env rest = some ws ∧ vs = .cons v ws := by
  simp only [evalList] at h
  split at h
  · next v ws hv hws =>
    simp only [Option.some.injEq] at h
    exact ⟨v, ws, hv, hws, h.symm⟩
  · simp at h

/-- `foldVals_invariant` for a `fold` expression: say what the list and the starting value are, give an invariant
that holds at the start and that the body keeps, and it holds of the result. -/
theorem eval_fold_invariant {env : Env} {xs init body : Expr} {acc x : String} {vs : Values} {i r : Value}
    (I : List Value → Value → Prop) (hxs : eval wd env xs = some (.list vs)) (hi : eval wd env init = some i)
    (h0 : I [] i)
    (hstep : ∀ done a v a', v ∈ vs.toList → I done a → eval wd ((x, v) :: (acc, a) :: env) body = some a' →
      I (done ++ [v]) a')
    (h : eval wd env (.fold xs init acc x body) = some r) : I vs.toList r := by
  simp only [eval, hxs, hi] at h
  simpa using foldVals_invariant I vs [] i r h0 hstep h

/-- An optional is absent, or a value of its type. -/
theorem hasType_opt {v : Value} {t : Ty} :
    HasType v (Ty.opt t) ↔ v = .tag "none" (.record .nil) ∨ ∃ p, v = .tag "some" p ∧ HasType p t := by
  constructor
  · intro h
    cases h with
    | tag hf hp =>
      rename_i n p ct
      simp only [Fields.find?] at hf
      split at hf
      · rename_i hn
        simp at hf
        subst hf hn
        exact .inl (by rw [hasType_unit.mp hp])
      · split at hf
        · rename_i hn
          simp at hf
          subst hf hn
          exact .inr ⟨p, rfl, hp⟩
        · simp at hf
  · rintro (rfl | ⟨p, rfl, hp⟩)
    · exact none_has t
    · exact some_has hp

/-- A map is its entries, each a `{ key, value }` of the map's types, in the order of their keys. -/
theorem hasType_map {m : Value} {k v : Ty} :
    HasType m (.map k v) ↔ ∃ vs, m = .list vs ∧ AllHave vs (Ty.entry k v) ∧ ascending vs.toList = true :=
  ⟨fun h => by cases h with | map hvs ha => exact ⟨_, rfl, hvs, ha⟩, fun ⟨_, h, hvs, ha⟩ => h ▸ .map hvs ha⟩

/-- A set is its elements in order. -/
theorem hasType_set {m : Value} {t : Ty} :
    HasType m (.set t) ↔ ∃ vs, m = .list vs ∧ AllHave vs t ∧ ascending vs.toList = true :=
  ⟨fun h => by cases h with | set hvs ha => exact ⟨_, rfl, hvs, ha⟩, fun ⟨_, h, hvs, ha⟩ => h ▸ .set hvs ha⟩

/-- A value of a scalar type is one its test accepts. `flow_intro` uses it, and then the test says what the value
is: for a sized integer, a number within the range. -/
theorem hasType_scalar {v : Value} {s : Scalar} : HasType v (.scalar s) ↔ s.holds v = true :=
  ⟨fun h => by cases h; assumption, .scalar⟩

/-- A sized integer, a date, a time or an instant is a number within its bounds. -/
theorem Scalar.holds_bounds {s : Scalar} {v : Value} {lo hi : Int} (hb : s.bounds? = some (lo, hi))
    (hd : s ≠ .duration := by decide) : s.holds v = true ↔ ∃ i, v = .int i ∧ lo ≤ i ∧ i ≤ hi := by
  cases s <;> simp [Scalar.bounds?, Scalar.range?] at hb hd <;> obtain ⟨rfl, rfl⟩ := hb <;>
    cases v <;> simp [Scalar.holds, Scalar.bounds?, Scalar.range?]

/-- A number is a sized integer, a date, a time or an instant when it is within the bounds. -/
theorem Scalar.holds_int {s : Scalar} {lo hi : Int} (hb : s.bounds? = some (lo, hi)) (i : Int)
    (hd : s ≠ .duration := by decide) : s.holds (.int i) = true ↔ lo ≤ i ∧ i ≤ hi := by
  rw [Scalar.holds_bounds hb hd]
  simp

/-- The day of an instant is a date: the years an instant covers are the years a date does. -/
theorem Calendar.dateOf_holds {i : Int} (h : Scalar.holds .instant (.int i) = true) :
    Scalar.holds .date (.int (Calendar.dateOf i)) = true := by
  rw [Scalar.holds_int (by rfl)] at h ⊢
  unfold Calendar.dateOf Calendar.nanosPerDay
  omega

/-- A decimal is a whole number and a scale. -/
theorem Scalar.holds_decimal {v : Value} : Scalar.holds .decimal v = true ↔ ∃ u scale, v = .decimal u scale := by
  cases v <;> simp [Scalar.holds, Scalar.bounds?, Scalar.range?]

/-- A duration is any whole number of nanoseconds. -/
theorem Scalar.holds_duration {v : Value} : Scalar.holds .duration v = true ↔ ∃ n, v = .int n := by
  cases v <;> simp [Scalar.holds]

/-- A UUID is text in the 8-4-4-4-12 form, in lower case. -/
theorem Scalar.holds_uuid {v : Value} : Scalar.holds .uuid v = true ↔ ∃ t, v = .text t ∧ isUuid t = true := by
  cases v <;> simp [Scalar.holds, Scalar.bounds?, Scalar.range?]

/-- A URI is text with a scheme. -/
theorem Scalar.holds_uri {v : Value} : Scalar.holds .uri v = true ↔ ∃ t, v = .text t ∧ isUri t = true := by
  cases v <;> simp [Scalar.holds, Scalar.bounds?, Scalar.range?]

@[simp] theorem Base.get_text (s : String) : Base.get .text (.text s) = some s := rfl
@[simp] theorem Base.get_int (i : Int) : Base.get .int (.int i) = some i := rfl
@[simp] theorem Base.get_bool (b : Bool) : Base.get .bool (.bool b) = some b := rfl

/- The element type is left out of the index: `Base.T` is recursive, and simp's index can't match through it. -/
@[simp] theorem getAll_text : ∀ (vs : Values), @getAll (no_index _) (Base.get .text) vs = textsOf vs
  | .nil => rfl
  | .cons v rest => by
    cases v <;> simp [getAll, textsOf, Base.get, getAll_text rest] <;> cases textsOf rest <;> simp

@[simp] theorem getAll_int : ∀ (vs : Values), @getAll (no_index _) (Base.get .int) vs = intsOf vs
  | .nil => rfl
  | .cons v rest => by
    cases v <;> simp [getAll, intsOf, Base.get, getAll_int rest] <;> cases intsOf rest <;> simp

@[simp] theorem putAll_eq {α : Type} (put : α → Value) : ∀ (l : List α), putAll put l = Values.ofList (l.map put)
  | [] => rfl
  | _ :: rest => by simp [putAll, Values.ofList, putAll_eq put rest]

@[simp] theorem textsOf_ofList : ∀ (l : List String), textsOf (Values.ofList (l.map .text)) = some l
  | [] => rfl
  | s :: rest => by simp [Values.ofList, textsOf, textsOf_ofList rest]

@[simp] theorem intsOf_ofList : ∀ (l : List Int), intsOf (Values.ofList (l.map .int)) = some l
  | [] => rfl
  | i :: rest => by simp [Values.ofList, intsOf, intsOf_ofList rest]

/-- Whether the value is a text that a Lean test accepts. For stating what a `filter` over texts keeps. -/
def Value.textHas (q : String → Bool) : Value → Bool
  | .text s => q s
  | _ => false

@[simp] theorem Value.textHas_text (q : String → Bool) (s : String) : (Value.text s).textHas q = q s := rfl

/-- A text is empty or has a size above nothing. -/
theorem Text.size_zero_or_pos (s : String) : Text.size s = 0 ∨ 0 < Text.size s := by
  unfold Text.size; omega

/-- `filter` keeps the elements a Lean test accepts, when the flow's test agrees with it on every element. -/
theorem filterVals_eq (f : Value → Option Value) (p : Value → Bool) : ∀ (vs : Values),
    (∀ v ∈ vs.toList, f v = some (.bool (p v))) → filterVals f vs = some (Values.ofList (vs.toList.filter p))
  | .nil, _ => rfl
  | .cons v rest, h => by
    have hv := h v (by simp [Values.toList])
    have hr := filterVals_eq f p rest (fun w hw => h w (by simp [Values.toList, hw]))
    cases hp : p v <;> simp [filterVals, hv, hr, hp, Values.toList, Values.ofList]

/-! The lengths of what the list operations give. `reverse` keeps its length by `List.length_reverse`. -/

theorem Text.clamp_le (i : Int) (n : Nat) : Text.clamp i n ≤ n := by
  unfold Text.clamp
  split
  · exact Nat.zero_le n
  · exact Nat.min_le_right _ _

theorem length_takeL (l : List Value) (n : Int) : (takeL l n).length = Text.clamp n l.length := by
  simp [takeL, List.length_take, Nat.min_eq_left (Text.clamp_le n l.length)]

theorem length_dropL (l : List Value) (n : Int) : (dropL l n).length = l.length - Text.clamp n l.length := by
  simp [dropL]

theorem length_insertBy {α : Type} (le : α → α → Bool) (x : α) : ∀ (l : List α),
    (insertBy le x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    simp only [insertBy]
    split
    · simp [length_insertBy le x ys]
    · simp

theorem length_sortFold {α : Type} (le : α → α → Bool) : ∀ (l acc : List α),
    (l.foldl (fun sorted x => insertBy le x sorted) acc).length = acc.length + l.length
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.length_cons]
    rw [length_sortFold le xs, length_insertBy]
    omega

/-- A sort keeps its length. -/
theorem length_sortL {α : Type} (le : α → α → Bool) (l : List α) : (sortL le l).length = l.length := by
  simp [sortL, length_sortFold]

/-- Putting an entry in a map, or an element in a set, adds at most one. -/
theorem length_insertK (x : Value) : ∀ (l : List Value), (insertK x l).length ≤ l.length + 1
  | [] => by simp [insertK]
  | y :: ys => by
    have ih := length_insertK x ys
    unfold insertK
    split
    · simp
    · split
      · simp only [List.length_cons]; omega
      · split <;> simp

theorem length_distinctL : ∀ (l : List Value), (distinctL l).length ≤ l.length
  | [] => Nat.le_refl 0
  | v :: rest => by
    simp only [distinctL, List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) (length_distinctL rest))

theorem length_filterVals (f : Value → Option Value) : ∀ (vs ws : Values), filterVals f vs = some ws →
    ws.length ≤ vs.length
  | .nil, ws, h => by
    simp [filterVals] at h
    subst h
    exact Nat.le_refl _
  | .cons v rest, ws, h => by
    simp only [filterVals] at h
    split at h
    · rename_i ws' _ hr
      simp at h
      subst h
      simp only [Values.length]
      exact Nat.succ_le_succ (length_filterVals f rest ws' hr)
    · rename_i ws' _ hr
      simp at h
      subst h
      simp only [Values.length]
      exact Nat.le_succ_of_le (length_filterVals f rest ws' hr)
    · simp at h

theorem Bytes.length_toHexL : ∀ (bs : List Nat), (Bytes.toHexL bs).length = 2 * bs.length
  | [] => rfl
  | _ :: rest => by simp only [Bytes.toHexL, List.length_cons, Bytes.length_toHexL rest]; omega

/-- Hex has two characters for each byte. -/
theorem Bytes.size_toHex (bs : List Nat) : Text.size (Bytes.toHex bs) = 2 * bs.length := by
  simp [Text.size, Bytes.toHex, Bytes.length_toHexL]

/-- `split` always gives at least one piece. -/
theorem Text.length_split_pos (t d : String) : 0 < (Text.split t d).length :=
  List.length_pos_iff.mpr (Text.split_ne_nil t d)

end Flow
