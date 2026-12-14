import TransBand6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}
variable (hm : Model X f h r)
include hm

lemma Model.edge (hp : 1≤ i) (hi : i≤A) (ha : A≤X) :
    -(h i/A) ≤ h i/i * (H base (X/i) - H base (A/i)) := by
  have hh := (abs_le.mp (Weight.tail (Nat.div_le_div_right ha : A/i≤X/i))).1
  have hp' : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  have hv : (1:ℝ)/((A/i:ℕ)+1)≤(i:ℝ)/A := by
    rw [div_le_div_iff₀ (by positivity) hp']
    linarith only [fl_lt A hp]
  have ht : -(i:ℝ)/A≤H base (X/i)-H base (A/i) := by
    rw [neg_div]
    exact (neg_le_neg hv).trans hh
  have hi' : 0<(i:ℝ) := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (hm.small (hi.trans ha)))
  exact le_of_eq (by field_simp)

lemma Model.harmonic (ha : A≤X) :
    2/3*(H h X-H h A)-total h A/A≤H f X-H f A := by
  have hs : Icc 1 A ⊆ Icc 1 X := Icc_subset_Icc le_rfl ha
  rw [hm.eqn,H_conv,H_conv,← sum_sdiff (f:=fun i => h i/i*H base (X/i)) hs,add_sub_assoc]
  have he : H h X-H h A=∑ d∈Icc 1 X \ Icc 1 A, h d/d := (sum_sdiff_eq_sub hs).symm
  rw [he,sub_eq_add_neg,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro d hd
    obtain ⟨hp,hu⟩ := mem_Icc.mp (mem_sdiff.mp hd).1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Weight.lower (Nat.div_pos hu hp)) (hm.small hu)
  rw [total,Finset.sum_div,← sum_neg_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro d hd
  rw [← mul_sub]
  exact hm.edge (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 ha

end FourSquareRefinement.Transfer
