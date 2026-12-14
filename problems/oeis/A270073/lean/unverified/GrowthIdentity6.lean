import GrowthBand6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}


lemma diff_eq (h r : ArithmeticFunction ℝ) (ha : A≤B) :
    H (h*r) B-H (h*r) A =
      ∑ i∈Icc 1 B,h i/i*(H r (B/i)-H r (A/i)) := by
  rw [H_conv,H_conv]
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  apply sum_subset (Icc_subset_Icc le_rfl ha)
  intro i hi h
  rw [mem_Icc] at h hi
  rw [Nat.div_eq_of_lt (by omega : A< i),H,total_zero,mul_zero]

lemma norm_nonneg (h : ArithmeticFunction ℝ) (i : ℕ) : 0≤norm h i/i :=
  div_nonneg (abs_nonneg _) (by positivity)

lemma norm_mono (h : ArithmeticFunction ℝ) (ha : A≤B) :
    H (norm h) A≤H (norm h) B :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl ha) (fun i _ _ => norm_nonneg h i)

lemma delta (r : ArithmeticFunction ℝ) (ha : A≤B) :
    |H r B-H r A|≤H (norm r) B-H (norm r) A := by
  have hs := Icc_subset_Icc (le_refl 1) ha
  unfold H total
  rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs]
  apply (abs_sum_le_sum_abs _ _).trans
  exact le_of_eq (sum_congr rfl fun i _ => by rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i)];rfl)

lemma Data.norm_eq (z : Data X f h r) (ha : A≤X) :
    H (norm h) A=H h A := by
  unfold H total
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun t : ℝ => t/i) (abs_of_nonneg (z.toModel.pos ((mem_Icc.mp hi).2.trans ha)))

lemma Data.norm_log (z : Data X f h r) (n : ℕ) :
    twistLog (norm h) n≤(norm h*norm r) n := by
  have hl : 0≤log n := by
    rcases Nat.eq_zero_or_pos n with hn|hn
    · simp [hn]
    exact log_nonneg (by exact_mod_cast hn)
  have he : twistLog (norm h) n=|twistLog h n| := by
    change log n*|h n|=|log n*h n|
    rw [abs_mul,abs_of_nonneg hl]
  rw [he,z.recu,conv,conv]
  apply (abs_sum_le_sum_abs _ _).trans
  exact le_of_eq (sum_congr rfl fun i _ => abs_mul _ _)

end FourSquareRefinement.Growth
