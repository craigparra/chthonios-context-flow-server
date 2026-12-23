import Flow.Text
/-! Facts about the text operations. The echo's promise rests on the first: joining what `split` gives, with the
same delimiter, gives the text back. -/
namespace Flow.Text

theorem splitGo_ne_nil (d : List Char) : ∀ (skip : Nat) (s : List Char), splitGo d skip s ≠ []
  | _, [] => by simp [splitGo]
  | skip + 1, _ :: cs => by simpa [splitGo] using splitGo_ne_nil d skip cs
  | 0, c :: cs => by
    simp only [splitGo]
    split
    · simp
    · split <;> simp

theorem joinL_cons_head (d : List Char) (c : Char) (p : List Char) (ps : List (List Char)) :
    joinL d ((c :: p) :: ps) = c :: joinL d (p :: ps) := by
  cases ps <;> simp [joinL]

theorem joinL_nil_head (d : List Char) {ps : List (List Char)} (h : ps ≠ []) : joinL d ([] :: ps) = d ++ joinL d ps := by
  cases ps with
  | nil => exact absurd rfl h
  | cons q rest => simp [joinL]

theorem isPrefixOf_drop {d s : List Char} (h : d.isPrefixOf s = true) : d ++ s.drop d.length = s := by
  obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp h
  simp

/-- Joining the pieces gives back what was split, less the characters passed over. -/
theorem joinL_splitGo (d : List Char) (hd : d ≠ []) : ∀ (skip : Nat) (s : List Char),
    joinL d (splitGo d skip s) = s.drop skip
  | _, [] => by simp [splitGo, joinL]
  | skip + 1, _ :: cs => by simpa [splitGo] using joinL_splitGo d hd skip cs
  | 0, c :: cs => by
    simp only [splitGo]
    split
    · rename_i hp
      rw [joinL_nil_head d (splitGo_ne_nil d _ cs), joinL_splitGo d hd _ cs]
      have h := isPrefixOf_drop hp
      cases d with
      | nil => exact absurd rfl hd
      | cons x rest => simpa using h
    · have ih := joinL_splitGo d hd 0 cs
      split
      · rename_i p ps heq
        rw [joinL_cons_head, ← heq, ih]
        simp
      · rename_i heq
        exact absurd heq (splitGo_ne_nil d 0 cs)

theorem joinL_splitL (s d : List Char) : joinL d (splitL s d) = s := by
  unfold splitL
  split
  · simp [joinL]
  · rename_i hd
    simpa using joinL_splitGo d hd 0 s

theorem splitL_ne_nil (s d : List Char) : splitL s d ≠ [] := by
  unfold splitL
  split
  · simp
  · exact splitGo_ne_nil d 0 s

end Flow.Text

namespace Flow

/-- Joining what `split` gives, with the same delimiter, gives the text back. -/
theorem Text.join_split (t d : String) : Text.join (Text.split t d) d = t := by
  simp [Text.join, Text.split, List.map_map, Function.comp_def, Text.joinL_splitL]

theorem Text.split_ne_nil (t d : String) : Text.split t d ≠ [] := by
  simp [Text.split, Text.splitL_ne_nil]

end Flow
