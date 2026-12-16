import TestTable
namespace TernaryBound

lemma trinum_zero (k : ℕ) : trinum k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [trinum, ih]

lemma trinum_bound (k : ℕ) {i : ℕ} (hi : i ≤ 1800) :
    trinum k i ≤ 310000 * 3^k := by
  induction k generalizing i with
  | zero => simpa [trinum] using small_seed hi
  | succ k ih =>
    rw [trinum, pow_succ, ← mul_assoc]
    have h₁ := ih (i := i-1) (by omega)
    have h₂ := ih (i := i-2) (by omega)
    have h₃ := ih hi
    omega

set_option maxRecDepth 5000 in
set_option exponentiation.threshold 2000 in
lemma table_lane {k : ℕ} (hk : k ≤ 744) (i : ℕ) (hi : i ≤ 1800) :
    lane rad (table k) i = trinum k i := by
  have hr : 310000 < rad := by decide +kernel
  have hp : 0 < rad := by decide +kernel
  induction k generalizing i with
  | zero =>
    rw [table, pow_zero, mul_one, lane_pack hr (by decide) (by omega), zero_add, trinum]
  | succ k ih =>
    have hi' := ih (by omega)
    let z := table k
    have hz : lane rad z 0 = 0 := (hi' 0 (by decide)).trans (trinum_zero k)
    have hz' : lane rad (rad*z) 0 = 0 := (lane_mul hp hz 0).trans hz
    have hstep (j : ℕ) (hj : j ≤ 1800) :
        lane rad z j + lane rad (rad*z) j + lane rad (rad*(rad*z)) j < rad := by
      rw [lane_mul hp hz' j, lane_mul hp hz, lane_mul hp hz]
      change lane rad (table k) j + lane rad (table k) (j-1) +
        lane rad (table k) (j-1-1) < _
      rw [hi' j hj, hi' _ (by omega), hi' _ (by omega)]
      have s := trinum_bound (k+1) hj
      rw [trinum] at s
      exact s.trans_lt ((Nat.mul_le_mul_left 310000 (Nat.pow_le_pow_right (by decide) hk)).trans_lt
        (by decide +kernel : 310000*3^744 < rad))
    have h₁ (j : ℕ) (hj : j ≤ 1800) :
        lane rad (z+rad*z) j = lane rad z j + lane rad (rad*z) j := by
      apply lane_add
      intro u hu
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (hstep u (hu.trans hj))
    have he : table (k+1) = z + rad*z + rad*(rad*z) := by
      unfold z table
      rw [pow_succ]
      ring
    rw [he, lane_add (by
      intro u hu
      rw [h₁ u (hu.trans hi)]
      exact hstep u (hu.trans hi)), h₁ i hi, lane_mul hp hz',
      lane_mul hp hz, lane_mul hp hz]
    unfold z
    rw [hi' _ hi, hi' _ (by omega), hi' _ (by omega)]
    rfl

