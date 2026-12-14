import TransBasic6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}
variable (hm : Model X f h r)
include hm

lemma Model.psi (hN : N≤X) :
    total ⇑(twistLog h) N≤12*N*H h N := by
  rw [hm.recu,total_conv,H,total,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hu⟩ := mem_Icc.mp hi
  have hp : 0<(i:ℝ) := by positivity
  have hl : ((N/i:ℕ):ℝ)≤(N:ℝ)/i :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast Nat.div_mul_le_self N i)
  have he := (hm.r_psi ((Nat.div_le_self N i).trans hN)).trans
    (mul_le_mul_of_nonneg_left hl (by norm_num))
  exact (mul_le_mul_of_nonneg_left he (hm.pos (hu.trans hN))).trans_eq (by ring)

lemma Model.early (hN : N≤X) :
    log N*total h N≤13*N*H h N := by
  have he : log N*total h N≤total ⇑(twistLog h) N+N*H h N := by
    unfold H total
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,hu⟩ := mem_Icc.mp hi
    have hp : 0<(i:ℝ) := by positivity
    have hp' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hh := log_le_sub_one_of_pos (div_pos hp' hp)
    rw [log_div hp'.ne' hp.ne'] at hh
    change _≤log i*h i+_
    exact (mul_le_mul_of_nonneg_right (show log N≤log i+N/i by linarith)
      (hm.pos (hu.trans hN))).trans_eq (by ring)
  linarith only [he,hm.psi hN]

end FourSquareRefinement.Transfer
