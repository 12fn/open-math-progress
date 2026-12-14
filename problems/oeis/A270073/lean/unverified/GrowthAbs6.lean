import GrowthDouble6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable (z : Data X f h r)
include z

lemma Data.absolute (ha : 0<A) (hab : A≤B) (hi : i∈Icc 1 B) :
    H (norm r) (B/i)-H (norm r) (A/i)≤2*(log B-log A+8) := by
  obtain ⟨hp,hi⟩ := mem_Icc.mp hi
  rcases le_or_gt i A with h|h
  · linarith only [z.up (Nat.div_pos h hp) (Nat.div_le_div_right hab),
      (log_div hp hi).2,(log_div hp h).1]
  rw [Nat.div_eq_of_lt h,show H (norm r) 0=0 from total_zero _]
  have hh := log_le_log (show 0<(A:ℝ) by positivity)
    (show (A:ℝ)≤ i by exact_mod_cast h.le)
  linarith only [hh,(log_div hp hi).2,z.top (B/i)]

lemma Data.abs_tail (ha : 0<A) (hab : A≤B) :
    log A*(H (norm h) B-H (norm h) A)≤2*(log B-log A+8)*H (norm h) B := by
  have hs := Icc_subset_Icc (le_refl 1) hab
  apply le_trans (b:=H (norm h*norm r) B-H (norm h*norm r) A)
  · unfold H total
    rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,mul_sum]
    apply sum_le_sum
    intro i hi
    have ht := (mem_sdiff.mp hi).2
    have hu := mem_Icc.mp (mem_sdiff.mp hi).1
    rw [mem_Icc] at ht
    have he := log_le_log (show 0<(A:ℝ) by positivity)
      (show (A:ℝ)≤ i by exact_mod_cast (show A≤ i by omega))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right he (abs_nonneg (h i))).trans (z.norm_log i)) (by positivity)
  rw [diff_eq _ _ hab]
  conv_rhs => rhs;rw [H,total]
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (z.absolute ha hab hi) (norm_nonneg _ _)

end FourSquareRefinement.Growth
