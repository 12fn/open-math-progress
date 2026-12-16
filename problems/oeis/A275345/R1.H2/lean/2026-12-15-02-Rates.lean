import NewtonG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def rate (j : ℕ) : ℝ := (j : ℝ)^5 / 4^(j+1)

lemma rate_nn (j : ℕ) : 0 ≤ rate j := by unfold rate; positivity

lemma rate_pos {j : ℕ} (hj : 0 < j) : 0 < rate j := by unfold rate; positivity

lemma rate_step {j : ℕ} {C : ℝ} (h : ((j : ℝ)+1)^5 ≤ 4*C*j^5) :
    rate (j+1) ≤ C * rate j := by
  unfold rate
  rw [Nat.cast_add_one, pow_succ (4 : ℝ) (j+1)]
  field_simp
  linarith

lemma rate_drop {j : ℕ} (hj : 4 ≤ j) :
    rate (j+1) ≤ 19/20 * rate j := by
  apply rate_step
  have h : (j : ℝ)+1 ≤ 5/4*j := by
    have : 4 ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  apply le_trans (pow_le_pow_left₀ (by positivity) h 5)
  rw [mul_pow]
  gcongr
  norm_num

lemma rate_dec {i j : ℕ} (hi : 4 ≤ i) (h : i ≤ j) : rate j ≤ rate i := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih =>
    exact (rate_drop (hi.trans h)).trans
      ((mul_le_of_le_one_left (rate_nn _) (by norm_num)).trans ih)

lemma rate_le_one (j : ℕ) : rate j ≤ 1 := by
  by_cases h : 4 ≤ j
  · exact (rate_dec le_rfl h).trans (by norm_num [rate])
  interval_cases j <;> norm_num [rate]

lemma rate_decay (j : ℕ) : rate j ≤ 2^8 * (1/2)^j := by
  by_cases hj : j < 7
  · interval_cases j <;> norm_num [rate]
  push Not at hj
  induction j,hj using Nat.le_induction with
  | base => norm_num [rate]
  | succ j hj ih =>
    have h : (j : ℝ)+1 ≤ 8/7*j := by
      have : 7 ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have he : rate (j+1) ≤ 1/2 * rate j := by
      apply rate_step
      apply le_trans (pow_le_pow_left₀ (by positivity) h 5)
      rw [mul_pow]
      gcongr
      norm_num
    rw [pow_succ (1/2 : ℝ), ← mul_assoc, mul_comm _ (1/2 : ℝ)]
    exact he.trans (mul_le_mul_of_nonneg_left ih (by norm_num))


lemma rate_spaced {i j : ℕ} (hi : 2 ≤ i) (h : i < j) :
    rate j ≤ 19/20 * rate i ∨ rate i ≤ 19/20 * rate j := by
  by_cases hi4 : 4 ≤ i
  · exact Or.inl ((rate_dec (i := i+1) (by omega) h).trans (rate_drop hi4))
  by_cases hj : j ≤ 5
  · interval_cases i <;> interval_cases j <;> norm_num [rate]
  left
  exact (rate_dec (i := 6) (by omega) (by omega : 6 ≤ j)).trans
    (by interval_cases i <;> norm_num [rate])

lemma rate_gap {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hne : i ≠ j)
    (hle : rate i ≤ rate j) : rate i ≤ 19/20 * rate j := by
  have hpos := rate_pos (show 0 < j by omega)
  rcases lt_or_gt_of_ne hne with h|h
  · exact (rate_spaced hi h).resolve_left (by linarith)
  · exact (rate_spaced hj h).resolve_right (by linarith)

lemma rate_min {m r : ℕ} (hm : 2 ≤ m) (hr : m ≤ r+6) :
    (1/2 : ℝ)^(2*(r+7)) ≤ rate m := by
  have h1 : 1 ≤ (m : ℝ)^5 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega))
  rw [rate,pow_mul,show (1/2 : ℝ)^2 = 1/4 by norm_num,div_pow,one_pow]
  gcongr ?_ / (4 : ℝ)^?_ <;> first | exact h1 | omega | norm_num

end
end Granvik
