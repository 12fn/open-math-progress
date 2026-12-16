import RowsG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


def magnitude (s : Multiset ℕ) (a k : ℕ) : ℝ :=
  (ladder s k : ℝ) * ((a+k).choose k : ℝ)

lemma magnitude_nn (s : Multiset ℕ) (a k : ℕ) : 0 ≤ magnitude s a k := by
  unfold magnitude
  have h : 0 ≤ (ladder s k : ℝ) := by exact_mod_cast ladder_nn s k
  positivity

lemma choose_consec (a k : ℕ) :
    ((a+k).choose k : ℝ)*(a+k+1 : ℝ) = ((a+(k+1)).choose (k+1) : ℝ)*(k+1 : ℝ) := by
  have h := Nat.choose_mul_succ_eq (a+k) k
  exact_mod_cast h.trans (Nat.choose_succ_right_eq (a+k+1) k).symm

lemma magnitude_ratio (s : Multiset ℕ) (a : ℕ) {k : ℕ} (hk : k < s.sum)
    (hd : 5*s.sum^2 ≤ a+s.sum) :
    2 * magnitude s a k ≤ 2/5 * magnitude s a (k+1) := by
  have hn : 0 ≤ (ladder s (k+1) : ℝ) := by exact_mod_cast ladder_nn s (k+1)
  have hc : (5*(s.sum:ℝ))*(k+1:ℝ) ≤ (a+k+1:ℝ) := by
    have h : (5*s.sum)*(k+1) ≤ a+k+1 := by
      have h1 := Nat.mul_le_mul (show 1 ≤ 5*s.sum by omega)
        (Nat.le_refl (s.sum-(k+1)))
      rw [one_mul,Nat.mul_sub] at h1
      have h2 := Nat.mul_le_mul_left (5*s.sum) (show k+1 ≤ s.sum from hk)
      rw [sq] at hd
      rw [← mul_assoc] at hd
      omega
    exact_mod_cast h
  have he : 5*(s.sum:ℝ)*((a+k).choose k : ℝ) ≤ ((a+(k+1)).choose (k+1) : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (k+1 : ℝ) by positivity)
    rw [← choose_consec, mul_comm _ ((a+k).choose k : ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hl : (ladder s k : ℝ) ≤ (s.sum : ℝ) * ladder s (k+1) := by
    rw [← Int.cast_natCast (R := ℝ) s.sum,← Int.cast_mul,Int.cast_le]
    exact ladder_ratio s k hk
  unfold magnitude
  linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((a+k).choose k : ℝ) by positivity),
    mul_le_mul_of_nonneg_left he hn]


lemma tower_prefix (s : Multiset ℕ) (a : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 2)
    (hd : 5*s.sum^2 ≤ a+s.sum) {k : ℕ} (hk : k ≤ s.sum) :
    ‖tower (ladder s) a k z‖ ≤ 5/3*magnitude s a k ∧
    magnitude s a k ≤ 3*‖tower (ladder s) a k z‖ := by
  induction k with
  | zero =>
    simp [tower,magnitude,ladder_zero]
    norm_num
  | succ k ih =>
    let w := (ladder s (k+1) : ℂ) * ((a+(k+1)).choose (k+1) : ℂ)
    have hw : ‖w‖ = magnitude s a (k+1) := by
      rw [show w = _ from rfl,norm_mul,ladder_norm,Complex.norm_natCast];rfl
    have he : tower (ladder s) a (k+1) z = tower (ladder s) a k z * z + w := by
      rw [tower,Finset.sum_range_succ,tower,Finset.sum_mul,Nat.sub_self,pow_zero,mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [show k+1-i=k-i+1 by omega,pow_succ,← mul_assoc]
    have ht : ‖tower (ladder s) a k z * z‖ ≤ 2/3*magnitude s a (k+1) := by
      rw [norm_mul]
      apply le_trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
      linarith [(ih (by omega)).1,magnitude_ratio s a hk hd]
    have hu := norm_add_le (tower (ladder s) a k z * z) w
    rw [← he,hw] at hu
    have hl := norm_sub_le (tower (ladder s) a (k+1) z) (tower (ladder s) a k z * z)
    rw [he,add_sub_cancel_left,hw,← he] at hl
    constructor <;> linarith

end
end Granvik
