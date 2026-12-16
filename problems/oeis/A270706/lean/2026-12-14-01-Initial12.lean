import Weighted
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid (distinct track block_top nonsquare limited)
def initial12 := (small 103).erase 7

lemma first12 : initial12.card = 12 ∧ 5001*10000^4 < ∏ p ∈ initial12, p := by decide +kernel

lemma small_case {m : ℕ} (hm : 0 < m) (hu : m ≤ 5001*10000^4)
    (hf : ∀ p ∈ distinct m, 7 < p) : (distinct m).card ≤ 11 := by
  by_contra! h
  apply first12.2.not_ge
  apply le_trans _ hu
  apply le_trans _ (Nat.le_of_dvd hm (dvd_trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (show distinct m ⊆ m.primeFactors from filter_subset ..))
      (Nat.prod_primeFactors_dvd m)))
  apply exchange (by decide : 1 ≤ 103) (first12.1.le.trans h)
  · exact fun p hp => (small_spec.mp (mem_erase.mp hp).2).1
  intro p hp hn
  have h1 := hf p hp
  exact le_of_not_gt fun he => hn (mem_erase.mpr ⟨h1.ne',
    small_spec.mpr ⟨he.le,(mem_filter.mp hp).2,by omega⟩⟩)

lemma top_L {H n b : ℕ} (ht : 10000 ≤ H) (h : Grid.block n H b) :
    log (↑(8*n+1:ℕ):ℝ) ≤ 6*L H := by
  have hh : 8*n+1 ≤ 80016*H^4 := by
    apply (Grid.block_top h).trans
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : H+1 ≤ 2*H) 4)).trans
    rw [mul_pow,←mul_assoc];norm_num
  apply (Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr hh)).trans
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have he : log 80016 ≤ 12 := by
    rw [Real.log_le_iff_le_exp (by norm_num),show (12:ℝ) = ↑(12:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (80016:ℝ) ≤ 2.7^12)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  norm_num
  unfold L
  linarith

end
end A270706.Refine
