import Flow.Decimal
/-!
Arithmetic on decimals of different scales, for proofs.

`Decimal.at_ a s` is the whole number that `a` is at the scale `s`. Take one `s` no smaller than any scale in the goal.
Then `le_at`, `lt_at`, `at_add` and `at_sub` turn a comparison of decimals into one of whole numbers, and `omega`
finishes it.
-/
namespace Flow.Decimal

/-- `a` as a whole number of the units of the scale `s`. It means something only when `a.2 ≤ s`. -/
def at_ (a : Int × Nat) (s : Nat) : Int := a.1 * pow10 (s - a.2)

theorem pow10_pos (n : Nat) : 0 < pow10 n := Int.pow_pos (by decide)

theorem pow10_add (m n : Nat) : pow10 (m + n) = pow10 m * pow10 n := Int.pow_add ..

/-- Going to a finer scale multiplies by the same power of ten whatever the number. -/
theorem at_finer (a : Int × Nat) {s t : Nat} (ha : a.2 ≤ s) (hs : s ≤ t) : at_ a t = at_ a s * pow10 (t - s) := by
  unfold at_
  rw [Int.mul_assoc, ← pow10_add]
  congr 2
  omega

theorem le_at {a b : Int × Nat} {s : Nat} (ha : a.2 ≤ s) (hb : b.2 ≤ s) : le a b = decide (at_ a s ≤ at_ b s) := by
  have hm : max a.2 b.2 ≤ s := by omega
  rw [at_finer a (Nat.le_max_left ..) hm, at_finer b (Nat.le_max_right ..) hm]
  simp only [le, align, at_]
  exact decide_eq_decide.mpr (Int.mul_le_mul_right (pow10_pos _)).symm

theorem lt_at {a b : Int × Nat} {s : Nat} (ha : a.2 ≤ s) (hb : b.2 ≤ s) : lt a b = decide (at_ a s < at_ b s) := by
  have hm : max a.2 b.2 ≤ s := by omega
  rw [at_finer a (Nat.le_max_left ..) hm, at_finer b (Nat.le_max_right ..) hm]
  simp only [lt, align, at_]
  exact decide_eq_decide.mpr (Int.mul_lt_mul_right (pow10_pos _)).symm

theorem scale_add (a b : Int × Nat) : (add a b).2 = max a.2 b.2 := rfl
theorem scale_sub (a b : Int × Nat) : (sub a b).2 = max a.2 b.2 := rfl

theorem at_add {a b : Int × Nat} {s : Nat} (ha : a.2 ≤ s) (hb : b.2 ≤ s) : at_ (add a b) s = at_ a s + at_ b s := by
  have hm : max a.2 b.2 ≤ s := by omega
  rw [at_finer a (Nat.le_max_left ..) hm, at_finer b (Nat.le_max_right ..) hm, ← Int.add_mul]
  rfl

theorem at_sub {a b : Int × Nat} {s : Nat} (ha : a.2 ≤ s) (hb : b.2 ≤ s) : at_ (sub a b) s = at_ a s - at_ b s := by
  have hm : max a.2 b.2 ≤ s := by omega
  rw [at_finer a (Nat.le_max_left ..) hm, at_finer b (Nat.le_max_right ..) hm, ← Int.sub_mul]
  rfl

/-- One decimal is below another exactly when the other isn't at most it. So `x <= d` and `d < x` leave no gap and
never both hold. -/
theorem lt_eq_not_le (a b : Int × Nat) : lt a b = !le b a := by
  rw [lt_at (Nat.le_max_left a.2 b.2) (Nat.le_max_right ..), le_at (Nat.le_max_right a.2 b.2) (Nat.le_max_left ..)]
  by_cases h : at_ a (max a.2 b.2) < at_ b (max a.2 b.2) <;> simp [h] <;> omega

end Flow.Decimal
