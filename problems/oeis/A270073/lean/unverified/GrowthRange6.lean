import GrowthSetup6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}


variable {t : ℝ} (z : Data X f h r) (b : Band X A B Y t)
include z b
lemma Data.worst (hi : i∈Icc 1 B) :
    -(5*t)*(norm h i/i)≤term h r A B i := by
  have hh := z.term_abs (b.xpos.trans_le b.ha) b.hb hi
  rw [b.width] at hh
  have ht := mul_le_mul_of_nonneg_right (show 2*(2*t+8)≤5*t by linarith [b.ht])
    (norm_nonneg h i)
  linarith only [(abs_le.mp hh).1,ht]

lemma Data.best (hi : i∈Icc 1 X \ Icc 1 Y) :
    9/20*t*(h i/i)≤term h r A B i := by
  obtain ⟨hi,hj⟩ := mem_sdiff.mp hi
  obtain ⟨hp,hi⟩ := mem_Icc.mp hi
  rw [mem_Icc] at hj
  have hv : B/i≤X := by
    have hh := b.div.trans (Nat.mul_le_mul_left X (show Y≤ i by omega))
    have hu : B/i≤X*i/i := Nat.div_le_div_right hh
    rwa [Nat.mul_div_cancel _ hp] at hu
  have hd := z.down (Nat.div_le_div_right b.hb) hv
  have ha := hi.trans b.ha
  rw [term,mul_comm (h i/i)]
  apply mul_le_mul_of_nonneg_right _ (z.toModel.small hi)
  linarith only [hd,(log_div hp ha).2,(log_div hp (ha.trans b.hb)).1,b.width,b.ht]

lemma Data.middle :
    9/20*t*(H h X-H h Y)≤∑ i∈Icc 1 X \ Icc 1 Y,term h r A B i := by
  unfold H total
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc (le_refl 1) b.hx),mul_sum]
  exact sum_le_sum fun _ hi => z.best b hi

lemma Data.ends :
    -(5*t)*(H (norm h) B-H h X+H h Y)≤
      (∑ i∈Icc 1 B \ Icc 1 X,term h r A B i) + ∑ i∈Icc 1 Y,term h r A B i := by
  rw [← z.norm_eq le_rfl,← z.norm_eq b.hx]
  unfold H total
  rw [← sum_sdiff_eq_sub (Icc_subset_Icc (le_refl 1) (b.ha.trans b.hb)),mul_add,mul_sum,mul_sum]
  exact add_le_add (sum_le_sum fun _ hi => z.worst b (mem_sdiff.mp hi).1)
    (sum_le_sum fun _ hi => z.worst b (Icc_subset_Icc le_rfl (b.hx.trans (b.ha.trans b.hb)) hi))

end FourSquareRefinement.Growth
