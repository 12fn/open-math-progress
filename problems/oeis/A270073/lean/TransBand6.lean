import TransScale6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}
variable (hm : Model X f h r)
include hm

lemma Model.tail (ha : A≤X) :
    H (twistLog h) X-H (twistLog h) A≤log X*(H h X-H h A) := by
  have hs : Icc 1 A ⊆ Icc 1 X := Icc_subset_Icc le_rfl ha
  unfold H total
  rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hu⟩ := mem_Icc.mp (mem_sdiff.mp hi).1
  change log i*h i/i≤_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (log_le_log (show 0<(i:ℝ) by positivity)
    (by exact_mod_cast hu)) (hm.small hu)

lemma Model.band (ha : A≤B) (hb : B≤X) (hn : N*B≤X) :
    (H r B-H r A)*H h N≤log X*(H h X-H h A) := by
  have hs : Icc 1 A ⊆ Icc 1 B := Icc_subset_Icc le_rfl ha
  have ht : Icc 1 B ⊆ Icc 1 X := Icc_subset_Icc le_rfl hb
  have hu := hs.trans ht
  apply le_trans _ (hm.tail (ha.trans hb))
  rw [hm.recu,mul_comm h r,H_conv,H_conv,le_sub_iff_add_le]
  have he : H r B-H r A=∑ d∈Icc 1 B \ Icc 1 A, r d/d := (sum_sdiff_eq_sub hs).symm
  rw [he,sum_mul,← sum_sdiff (f:=fun d => r d/d*H h (X/d)) hu]
  apply add_le_add
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset_sdiff ht (Subset.refl _)) _)
    · apply sum_le_sum
      intro d hd
      obtain ⟨hp,hd⟩ := mem_Icc.mp (mem_sdiff.mp hd).1
      exact mul_le_mul_of_nonneg_left (hm.mono ((Nat.le_div_iff_mul_le hp).mpr
        ((Nat.mul_le_mul_left N hd).trans hn)) (Nat.div_le_self _ _))
        (div_nonneg (hm.lim _ (hd.trans hb)).1 (by positivity))
    intro d hd _
    obtain ⟨hp,hd⟩ := mem_Icc.mp (mem_sdiff.mp hd).1
    exact mul_nonneg (div_nonneg (hm.lim d hd).1 (by positivity))
      (le_trans zero_le_one (hm.one (Nat.div_pos hd hp) (Nat.div_le_self _ _)))
  apply sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left (hm.mono (Nat.div_le_div_right (ha.trans hb))
    (Nat.div_le_self _ _)) (div_nonneg (hm.lim _ (mem_Icc.mp (hu hd)).2).1 (by positivity))

end FourSquareRefinement.Transfer
