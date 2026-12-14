import GrowthIdentity6
namespace FourSquareRefinement.Growth
open Finset Real Weight Transfer
open scoped ArithmeticFunction
variable {X Y N M A B L i j n : ℕ} {f h r : ArithmeticFunction ℝ}

variable (z : Data X f h r)
include z

lemma Data.raise (ha : 0<A) (hab : A≤B) (hb : B≤X) :
    (log B-log A-10001)*H h A ≤ 4*(log B*(H h B-H h A)) := by
  have hs := Icc_subset_Icc (le_refl 1) hab
  have hm : Model B f h r := ⟨z.eqn,z.init,z.recu,fun _ h => z.lim _ (h.trans hb)⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hm.tail hab) (by norm_num : (0:ℝ)≤4))
  rw [z.recu,diff_eq h r hab,H,total,mul_sum,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs _ )
  swap
  · intro i hi _
    exact mul_nonneg (by norm_num) (mul_nonneg (z.toModel.small ((mem_Icc.mp hi).2.trans hb))
      (sub_nonneg.mpr (hm.r_mono (Nat.div_le_div_right hab) (Nat.div_le_self _ _))))
  apply sum_le_sum
  intro i hi
  exact (mul_le_mul_of_nonneg_right (z.increase ha hab hb hi)
    (z.toModel.small ((mem_Icc.mp hi).2.trans (hab.trans hb)))).trans_eq (by ring)

lemma Data.dbl (hp : 0<A) (ha : A^2≤X) (hl : 10^6≤log A) :
    28/25*H h A≤H h (A^2) := by
  have he : A≤A^2 := Nat.le_self_pow (by decide) _
  have hh := z.raise hp he ha
  rw [Nat.cast_pow,log_pow] at hh
  norm_num at hh
  have hn := z.toModel.one hp (he.trans ha)
  apply le_of_mul_le_mul_left _ (show 0<log A by linarith)
  linarith only [hh,hn,mul_le_mul_of_nonneg_right hl (show 0≤H h A by linarith)]

end FourSquareRefinement.Growth
