import TransTotal6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}
variable (hm : Model X f h r)
include hm

lemma Model.upper (hN : N≤X) :
    3*H (twistLog h) N≤2*(log N+6)*H h N := by
  suffices hh : H (twistLog h) N+2*H (twistLog h) N≤2*(log N+6)*H h N by linarith
  conv_lhs => lhs;rw [hm.recu,H_conv]
  unfold H total
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hu⟩ := mem_Icc.mp hi
  have hp : 0<N/i := Nat.div_pos hu hi
  have hp' : 0<((N/i:ℕ):ℝ) := by positivity
  have ht := log_le_log (mul_pos hp' (show 0<(i:ℝ) by positivity))
    (show ((N/i:ℕ):ℝ)*i≤N by exact_mod_cast Nat.div_mul_le_self N i)
  rw [log_mul hp'.ne' (by positivity)] at ht
  have he := hm.r_cap hp ((Nat.div_le_self N i).trans hN)
  have hv := mul_le_mul_of_nonneg_left
    (show H r (N/i)≤2*(log N+6)-2*log i by linarith only [he,ht]) (hm.small (hu.trans hN))
  change h i/i*H r (N/i)+2*(log i*h i/i)≤_
  linarith only [hv,show log i*h i/i=log i*(h i/i) by ring]

lemma Model.lower (hp : 0<M) (hmn : M≤N) (hN : N≤X) :
    log M*(H h N-H h M)≤H (twistLog h) N := by
  have hs : Icc 1 M ⊆ Icc 1 N := Icc_subset_Icc le_rfl hmn
  unfold H total
  rw [← sum_sdiff_eq_sub hs,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset : Icc 1 N \ Icc 1 M ⊆ Icc 1 N) _)
  · apply sum_le_sum
    intro i hi
    have hn := mem_Icc.mp (mem_sdiff.mp hi).1
    have ht := (mem_sdiff.mp hi).2
    rw [mem_Icc] at ht
    change _≤log i*h i/i
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (log_le_log (show 0<(M:ℝ) by positivity) (by exact_mod_cast (show M≤ i by omega)))
      (hm.small (hn.2.trans hN))
  intro i hi _
  obtain ⟨hi,hu⟩ := mem_Icc.mp hi
  change 0≤log i*h i/i
  rw [mul_div_assoc]
  exact mul_nonneg (log_nonneg (by exact_mod_cast hi)) (hm.small (hu.trans hN))

end FourSquareRefinement.Transfer
