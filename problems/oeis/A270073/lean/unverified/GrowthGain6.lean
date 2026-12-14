import GrowthRange6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}


variable {t : ℝ} (z : Data X f h r) (b : Band X A B Y t)
include z b

lemma Data.main (hf : 14*H h Y≤H h X) :
    t*H h X/20≤H (twistLog h) B-H (twistLog h) A := by
  rw [z.recu,diff_eq _ _ b.hb]
  change _ ≤ ∑ i∈Icc 1 B,term h r A B i
  rw [← sum_sdiff (Icc_subset_Icc (le_refl 1) (b.ha.trans b.hb)),
      ← sum_sdiff (Icc_subset_Icc (le_refl 1) b.hx)]
  have hh := z.toModel.one b.xpos le_rfl
  linarith only [z.middle b,z.ends b,mul_le_mul_of_nonneg_left (z.close b) b.pos.le,
    mul_le_mul_of_nonneg_left hf b.pos.le,mul_nonneg b.pos.le (show 0≤H h X by linarith)]

lemma Data.adjust :
    H (twistLog h) B-H (twistLog h) A-log B*(H h B-H h A)≤
    2*t*(H (norm h) B-H h X) := by
  have hs := Icc_subset_Icc (le_refl 1) b.hb
  have he := norm_mono h b.ha
  rw [z.norm_eq le_rfl] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left he (H (norm h) B))
    (show 0≤2*t by linarith [b.ht]))
  unfold H total
  rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs,mul_sum,mul_sum,
      ← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,hu⟩ := mem_sdiff.mp hi
  obtain ⟨hp,hi⟩ := mem_Icc.mp hi
  rw [mem_Icc] at hu
  have ha := b.xpos.trans_le b.ha
  have hl := log_le_log (show 0<(A:ℝ) by positivity)
    (show (A:ℝ)≤ i by exact_mod_cast (show A≤ i by omega))
  have hh := log_le_log (show 0<(i:ℝ) by positivity) (show (i:ℝ)≤B by exact_mod_cast hi)
  change log i*h i/i-log B*(h i/i)≤2*t*(|h i|/i)
  rw [mul_div_assoc,← sub_mul] 
  have hn : |log i-log B|≤2*t := abs_le.mpr (by constructor <;> linarith [b.width])
  apply (le_abs_self _).trans
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i)]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

end FourSquareRefinement.Growth
