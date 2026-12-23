import Flow.Fits
import Flow.Theorems.Soundness
/-!
A world that fits exists, so a theorem about every world that fits isn't about nothing.

It rests on `Ty.inhabited`: a provided interface may promise a result only of a type that has a value, and the type
checker refuses a call of one that promises anything else.
-/
namespace Flow

/-- One value of each scalar type. -/
def Scalar.sample : Scalar → Value
  | .decimal => .decimal 0 0
  | .float32 => .float false 0
  | .float64 => .float true 0
  | .bytes => .bytes []
  | .uuid => .text "00000000-0000-0000-0000-000000000000"
  | .uri => .text "a:"
  | _ => .int 0

theorem Scalar.sample_holds (s : Scalar) : s.holds s.sample = true := by
  cases s <;> decide

mutual
/-- A type the checker says has a value has one. -/
theorem Ty.inhabited_sound : ∀ (t : Ty), t.inhabited = true → ∃ v, HasType v t
  | .bool, _ => ⟨.bool true, .bool⟩
  | .int, _ => ⟨.int 0, .int⟩
  | .text, _ => ⟨.text "", .text⟩
  | .opaque, _ => ⟨.opaque "null", .opaque⟩
  | .scalar s, _ => ⟨s.sample, .scalar (Scalar.sample_holds s)⟩
  | .map _ _, _ => ⟨.list .nil, .map .nil rfl⟩
  | .set _, _ => ⟨.list .nil, .set .nil rfl⟩
  | .list _, _ => ⟨.list .nil, .list .nil⟩
  | .record fs, h => by
    obtain ⟨vs, hvs⟩ := Fields.allInhabited_sound fs (by simpa [Ty.inhabited] using h)
    exact ⟨.record vs, .record hvs⟩
  | .union cs, h => by
    obtain ⟨n, ct, v, _, hf, hv⟩ := Fields.anyInhabited_sound cs [] (by simpa [Ty.inhabited] using h)
    exact ⟨.tag n v, .tag hf hv⟩
theorem Fields.allInhabited_sound : ∀ (fs : Fields), fs.allInhabited = true → ∃ vs, FieldsHave vs fs
  | .nil, _ => ⟨.nil, .nil⟩
  | .cons n t rest, h => by
    simp only [Fields.allInhabited, Bool.and_eq_true] at h
    obtain ⟨v, hv⟩ := Ty.inhabited_sound t h.1
    obtain ⟨vs, hvs⟩ := Fields.allInhabited_sound rest h.2
    exact ⟨.cons n v vs, .cons hv hvs⟩
theorem Fields.anyInhabited_sound : ∀ (cs : Fields) (seen : List String), cs.anyInhabited seen = true →
    ∃ n ct v, n ∉ seen ∧ cs.find? n = some ct ∧ HasType v ct
  | .nil, _, h => by simp [Fields.anyInhabited] at h
  | .cons n t rest, seen, h => by
    simp only [Fields.anyInhabited, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hs, ht⟩ | h
    · obtain ⟨v, hv⟩ := Ty.inhabited_sound t ht
      exact ⟨n, t, v, by simpa using hs, by simp [Fields.find?], hv⟩
    · obtain ⟨n', ct, v, hn, hf, hv⟩ := Fields.anyInhabited_sound rest (n :: seen) h
      simp only [List.mem_cons, not_or] at hn
      exact ⟨n', ct, v, hn.2, by simp [Fields.find?, Ne.symm hn.1, hf], hv⟩
end

/-- Some world answers within every signature. So what is proved of every world that fits is proved of one. -/
theorem World.fits_exists : ∃ w : World, w.Fits := by
  classical
  refine ⟨fun _ _ res _ =>
    if h : res.inhabited = true then Option.some (Classical.choose (Ty.inhabited_sound res h)) else Option.none, ⟨?_⟩⟩
  intro name params res args _ hres
  exact ⟨_, by simp [hres], Classical.choose_spec (Ty.inhabited_sound res hres)⟩

end Flow
