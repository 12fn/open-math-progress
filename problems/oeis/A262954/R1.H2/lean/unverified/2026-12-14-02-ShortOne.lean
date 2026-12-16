import Bell
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

def thinCost (m Y : ℕ) := ∑ d ∈ shorts m Y, LogBound.tau d

theorem thin_control (hm : 0 < m) (hy : 1<Y) (hk : m≤Y^4) :
    LogBound.tau m ≤ 42^11 * thinCost m Y := by
  have hp := Real.log_pos (show (1:ℝ)<Y by exact_mod_cast hy)
  have h₁ := Real.log_le_log (by positivity : (0:ℝ) < m) (by exact_mod_cast hk : (m:ℝ)≤(Y:ℝ)^4)
  rw [Real.log_pow] at h₁
  have h₂ : Real.log Y ≤ 42*max 0 (Real.log Y - 61/250*Real.log m) := by
    norm_num at h₁
    linarith [le_max_right (0:ℝ) (Real.log Y - 61/250*Real.log m)]
  apply le_of_mul_le_mul_right _ (pow_pos hp 11)
  calc
    _ ≤ LogBound.tau m*(42*max 0 (Real.log Y - 61/250*Real.log m))^11 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h₂ _) (LogBound.tau_pos _)
    _ = 42^11*(LogBound.tau m*bell (Real.log Y - 61/250*Real.log m)) := by
      rw [bell,mul_pow,mul_left_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (shift_bell hm (Real.log Y)).trans
      rw [thinCost,sum_mul,← sum_subset (s₁:=shorts m Y) (s₂:=m.divisors)
        (filter_subset _ _) (f:=fun d => LogBound.tau d * bell (Real.log Y-Real.log d)) ?_]

      · refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (LogBound.tau_pos _)
        have hd' := Nat.pos_of_dvd_of_pos (short_mem.mp hd).1 hm
        exact pow_le_pow_left₀ (le_max_left ..)
          (max_le hp.le (sub_le_self _ (Real.log_nonneg (by exact_mod_cast hd')))) _
      intro d hd he
      have hh : Y<d := by
        by_contra! hl
        exact he (mem_filter.mpr ⟨hd,hl⟩)
      have hs := Real.log_le_log (by positivity : (0:ℝ)<Y) (by exact_mod_cast hh.le : (Y:ℝ)≤d)
      rw [bell,max_eq_left (sub_nonpos.mpr hs)]
      norm_num
end
end A262954.Window
