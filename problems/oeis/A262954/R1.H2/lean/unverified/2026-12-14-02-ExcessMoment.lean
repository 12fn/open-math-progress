import ExcessGrowth

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open scoped ArithmeticFunction.vonMangoldt
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_ne_zero_iff vonMangoldt_sum)

theorem moment_lower (hy : 0<Y) (hh : Y≤X) (n : ℕ) :
    log Y*(reserve n X-reserve n Y) ≤ moment n X := by
  have he : ((Icc 1 X).filter fun d => d≤Y) = Icc 1 Y := by
    ext d;simp only [mem_filter,mem_Icc];omega
  unfold reserve avg moment
  rw [← he,sum_filter,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro d hd
  have ha := div_nonneg (surplus_nn n d) (Nat.cast_nonneg (α:=ℝ) d)
  split
  · rw [sub_self,mul_zero]
    exact mul_nonneg ha (log_nonneg (by exact_mod_cast (mem_Icc.mp hd).1))
  next h =>
    rw [sub_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (Nat.cast_le.mpr (le_of_not_ge h))) ha

theorem moment_split (hz : 0<Z) (hx : 0<X) (hl : X≤Y*Z) (n : ℕ) :
    moment n X ≤ 4*((log Z+7)*reserve n X + (log X+7)*reserve n Y) := by
  apply (moment_upper n X).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh : ((Icc 1 X).filter fun q => q≤Z) ⊆ Icc 1 Z :=
    fun q h => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have ht : (∑ q∈Icc 1 X with q≤Z,Λ q/q)≤log Z+7 :=
    (sum_le_sum_of_subset_of_nonneg hh
      (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))).trans (SplitSieve.mertens_le hz)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right ht (reserve_nn n X))
    (mul_le_mul_of_nonneg_right (SplitSieve.mertens_le hx) (reserve_nn n Y)))
  rw [sum_mul,sum_mul,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hp := (mem_Icc.mp hq).1
  have hc := div_nonneg (show 0≤Λ q from vonMangoldt_nonneg) (Nat.cast_nonneg (α:=ℝ) q)
  split
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (reserve_mono (Nat.div_le_self _ _) n) hc)
      (mul_nonneg hc (reserve_nn _ _))
  next h =>
    rw [zero_add]
    have hh' : X/q≤Y := Nat.le_of_mul_le_mul_right
      ((Nat.div_mul_le_self _ _).trans (hl.trans (Nat.mul_le_mul_left Y (le_of_not_ge h)))) hp
    exact mul_le_mul_of_nonneg_left (reserve_mono hh' n) hc

theorem moment_gain (hz : 0<Z) (hy : 0<Y) (hk : 8*(log Z+7)≤log Y)
    (hx : X≤Y*Z) (n : ℕ) : reserve n X ≤ 12*reserve n Y := by
  rcases le_total X Y with hh|hh
  · exact (reserve_mono hh n).trans (le_mul_of_one_le_left (reserve_nn _ _) (by norm_num))
  have h₁ := (moment_lower hy hh n).trans (moment_split hz (hy.trans_le hh) hx n)
  have h₂ := log_le_log (show (0:ℝ)<X by have := hy.trans_le hh;positivity) (Nat.cast_le.mpr hx)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h₂
  have ht : 0<log Y := by linarith [log_nonneg (show (1:ℝ)≤Z by exact_mod_cast hz)]
  have hu : 8*(log X+7)≤9*log Y := by linarith
  apply le_of_mul_le_mul_left _ ht
  linarith only [h₁,mul_le_mul_of_nonneg_right hk (reserve_nn n X),
    mul_le_mul_of_nonneg_right hu (reserve_nn n Y),mul_nonneg ht.le (reserve_nn n Y)]

end
end A262954.LogMean

