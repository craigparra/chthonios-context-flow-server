import Flow.Typing
/-!
The order of keys: what keeps a map's entries and a set's elements in order. `Asc` says every element's key is below
every later one's. The test the type asks, `ascending`, looks only at neighbours, and the two agree because the
order is transitive.
-/
namespace Flow

theorem toList_ofList : ∀ (l : List Value), (Values.ofList l).toList = l
  | [] => rfl
  | v :: rest => by simp [Values.ofList, Values.toList, toList_ofList rest]

theorem keyLt_trans {a b c : Value} (h1 : keyLt a b = true) (h2 : keyLt b c = true) : keyLt a c = true := by
  cases a <;> cases b <;> simp [keyLt] at h1 <;> cases c <;> simp [keyLt] at h2 ⊢
  · exact Int.lt_trans h1 h2
  · exact String.lt_trans h1 h2

/-- Each element's key is below every later one's. -/
def Asc (l : List Value) : Prop := l.Pairwise (fun a b => keyLt (entryKey a) (entryKey b) = true)

theorem Asc.cons {a : Value} {l : List Value} :
    Asc (a :: l) ↔ (∀ b ∈ l, keyLt (entryKey a) (entryKey b) = true) ∧ Asc l := List.pairwise_cons

theorem ascending_iff : ∀ {l : List Value}, ascending l = true ↔ Asc l
  | [] => by simp [ascending, Asc]
  | [a] => by simp [ascending, Asc]
  | a :: b :: rest => by
    have ih := ascending_iff (l := b :: rest)
    simp only [ascending, Bool.and_eq_true]
    rw [ih]
    constructor
    · rintro ⟨hab, hasc⟩
      refine Asc.cons.mpr ⟨fun x hx => ?_, hasc⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hab
      · exact keyLt_trans hab ((Asc.cons.mp hasc).1 x hx)
    · intro h
      exact ⟨(Asc.cons.mp h).1 b (by simp), (Asc.cons.mp h).2⟩

theorem insertK_mem {x v : Value} : ∀ {l : List Value}, v ∈ insertK x l → v = x ∨ v ∈ l
  | [], h => by simp [insertK] at h; exact .inl h
  | y :: ys, h => by
    unfold insertK at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · exact .inr h
    · split at h
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (by simp [h])
        · rcases insertK_mem h with h | h
          · exact .inl h
          · exact .inr (by simp [h])
      · split at h
        · rcases List.mem_cons.mp h with h | h
          · exact .inl h
          · exact .inr (by simp [h])
        · exact .inr h

/-- Putting an element in its place keeps the order. -/
theorem insertK_asc {x : Value} : ∀ {l : List Value}, Asc l → Asc (insertK x l)
  | [], _ => by simp [insertK, Asc]
  | y :: ys, h => by
    obtain ⟨hy, hys⟩ := Asc.cons.mp h
    unfold insertK
    split
    · rename_i hxy
      refine Asc.cons.mpr ⟨fun b hb => ?_, h⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hxy
      · exact keyLt_trans hxy (hy b hb)
    · split
      · rename_i hyx
        refine Asc.cons.mpr ⟨fun b hb => ?_, insertK_asc hys⟩
        rcases insertK_mem hb with rfl | hb
        · exact hyx
        · exact hy b hb
      · split
        · rename_i hnext
          refine Asc.cons.mpr ⟨fun b hb => ?_, hys⟩
          cases ys with
          | nil => simp at hb
          | cons z zs =>
            simp only [belowFirst] at hnext
            rcases List.mem_cons.mp hb with rfl | hb
            · exact hnext
            · exact keyLt_trans hnext ((Asc.cons.mp hys).1 b hb)
        · exact h

theorem insertAll_mem {v : Value} : ∀ {xs acc : List Value}, v ∈ insertAll xs acc → v ∈ xs ∨ v ∈ acc
  | [], _, h => .inr h
  | x :: xs, acc, h => by
    have h' : v ∈ insertAll xs (insertK x acc) := h
    rcases insertAll_mem h' with h | h
    · exact .inl (by simp [h])
    · rcases insertK_mem h with h | h
      · exact .inl (by simp [h])
      · exact .inr h

theorem insertAll_asc : ∀ {xs acc : List Value}, Asc acc → Asc (insertAll xs acc)
  | [], _, h => h
  | _ :: xs, _, h => insertAll_asc (xs := xs) (insertK_asc h)

theorem Asc.filter {l : List Value} (p : Value → Bool) (h : Asc l) : Asc (l.filter p) := List.Pairwise.filter p h

end Flow
