import GrowthBase6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable (z : Data X f h r)
include z

lemma Data.up (ha : 0<A) (hb : A≤B) :
    H (norm r) B-H (norm r) A≤2*(log B-log A+7) := by
  have hs := Icc_subset_Icc (le_refl 1) hb
  apply le_trans (b:=2*(mass B-mass A))
  · unfold H total mass
    rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,mul_sum]
    apply sum_le_sum
    intro d hd
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (z.abs_bound d) (by positivity)
  linarith only [(mass_estimate (ha.trans_le hb)).2,(mass_estimate ha).1]

lemma Data.top (N : ℕ) : H (norm r) N≤2*(log N+6) := by
  rcases Nat.eq_zero_or_pos N with hn|hn
  · simp [hn,H,total_zero]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_estimate hn).2 (by norm_num : (0:ℝ)≤2))
  unfold H total mass
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (z.abs_bound d) (by positivity)

lemma Data.down (ha : A≤B) (hb : B≤X) :
    log B-log A-10000≤4*(H r B-H r A) := by
  have hs := Icc_subset_Icc (le_refl 1) ha
  apply le_trans (b:=Residue.count B-Residue.count A)
  · linarith only [abs_le.mp (Residue.approx B),abs_le.mp (Residue.approx A)]
  unfold H total Residue.count
  rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,mul_sum]
  apply sum_le_sum
  intro d hd
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (z.lower d ((mem_Icc.mp (mem_sdiff.mp hd).1).2.trans hb)) (by positivity)

lemma Data.increase (_ha : 0<A) (hab : A≤B) (hb : B≤X)
    (hi : i∈Icc 1 A) :
    log B-log A-10001 ≤ 4*(H r (B/i)-H r (A/i)) := by
  obtain ⟨hp,hi⟩ := mem_Icc.mp hi
  linarith only [(log_div hp hi).2,(log_div hp (hi.trans hab)).1,
    z.down (Nat.div_le_div_right hab) ((Nat.div_le_self B i).trans hb)]

end FourSquareRefinement.Growth
