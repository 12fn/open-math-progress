import GrowthGain6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable (z : Data X f h r)
include z

lemma Data.abs_psi (N : ℕ) : total ⇑(twistLog (norm h)) N≤12*N*H (norm h) N := by
  apply le_trans (b:=total ⇑(norm h*norm r) N)
  · exact sum_le_sum fun i _ => z.norm_log i
  rw [total_conv,H,total,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hu⟩ := mem_Icc.mp hi
  have hp : 0<(i:ℝ) := by positivity
  have hl : ((N/i:ℕ):ℝ)≤(N:ℝ)/i :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast Nat.div_mul_le_self N i)
  have hq : total (norm r) (N/i)≤2*(6*((N/i:ℕ):ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (psi_bound _) (by norm_num : (0:ℝ)≤2))
    rw [mul_sum]
    exact sum_le_sum fun d _ => z.abs_bound d
  have he := mul_le_mul_of_nonneg_left (show total (norm r) (N/i)≤12*(N/i:ℝ) by linarith)
    (show 0≤norm h i from abs_nonneg _)
  exact he.trans_eq (by ring)

lemma Data.early (N : ℕ) :
    log N*total (norm h) N≤13*N*H (norm h) N := by
  have he : log N*total (norm h) N≤total ⇑(twistLog (norm h)) N+N*H (norm h) N := by
    unfold H total
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,hu⟩ := mem_Icc.mp hi
    have hp : 0<(i:ℝ) := by positivity
    have hp' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hh := log_le_sub_one_of_pos (div_pos hp' hp)
    rw [Real.log_div hp'.ne' hp.ne'] at hh
    change _≤log i*norm h i+_
    exact (mul_le_mul_of_nonneg_right (show log N≤log i+N/i by linarith)
      (show 0≤norm h i from abs_nonneg _)).trans_eq (by ring)
  linarith only [he,z.abs_psi N]

end FourSquareRefinement.Growth
