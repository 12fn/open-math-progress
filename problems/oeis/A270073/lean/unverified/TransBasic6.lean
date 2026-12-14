import TransSum6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

variable (hm : Model X f h r)
include hm

lemma Model.small (hn : n≤X) : 0≤h n/n :=
  div_nonneg (hm.pos hn) (by positivity)

lemma Model.mono (hMN : M≤N) (hN : N≤X) : H h M≤H h N :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hMN)
    (fun _ h _ => hm.small ((mem_Icc.mp h).2.trans hN))

lemma Model.one (hp : 1≤N) (hN : N≤X) : 1≤H h N := by
  have hh : H h 1=1 := by simp [H,total,hm.init]
  exact hh.ge.trans (hm.mono hp hN)

lemma Model.r_mono (hMN : M≤N) (hN : N≤X) : H r M≤H r N :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hMN)
    (fun _ h _ => div_nonneg (hm.lim _ ((mem_Icc.mp h).2.trans hN)).1 (by positivity))

lemma Model.r_cap (hp : 0<N) (hN : N≤X) : H r N≤2*(log N+6) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_estimate hp).2 (by norm_num : (0:ℝ)≤2))
  rw [mass,mul_sum]
  unfold H total
  apply sum_le_sum
  intro d hd
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hm.lim d ((mem_Icc.mp hd).2.trans hN)).2 (by positivity)

lemma Model.r_psi (hN : N≤X) : total r N≤12*(N:ℝ) := by
  apply le_trans _ (show 2*(6*(N:ℝ))≤12*N by linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left (psi_bound N) (by norm_num : (0:ℝ)≤2))
  rw [mul_sum]
  exact sum_le_sum fun d hd => (hm.lim d ((mem_Icc.mp hd).2.trans hN)).2

end FourSquareRefinement.Transfer
