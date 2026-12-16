import AvgSignTail

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem sign_log (hu : 1≤u) (hn : u≤n) :
    |logAvg signOdd u-avg signOdd n*log u| ≤ 4 := by
  let F : ℝ → ℝ := fun t => logAvg signOdd t-avg signOdd n*log t
  have h (a b : ℝ) (k : ℕ) (h₁ : 1≤a) (h₂ : a≤b) (h₃ : b≤u)
      (ha : cover k a) (hb : cover k b) :
      |F b - F a| ≤ 4*(1/a-1/b) := by
    rcases Nat.eq_zero_or_pos k with hk|hk
    · have he : a=b := by have := hb.2;rw [hk,Nat.cast_zero] at this;linarith
      rw [he,sub_self,sub_self,abs_zero,mul_zero]
    have hp : 0<a := by linarith
    have hh : b≤2*a := by linarith [ha.1,hb.2]
    have hl := log_le_log hp h₂
    have hv : (k:ℝ)≤n := by linarith [ha.1]
    have ht : (1:ℝ)/k≤2/a := by
      rw [div_le_div_iff₀ (by positivity) hp]
      linarith [ha.2,show (1:ℝ)≤k by exact_mod_cast hk]
    have he := (avg_sign_tail hk (Nat.cast_le.mp hv)).trans ht
    rw [show F b-F a = (avg signOdd k-avg signOdd n)*(log b-log a) by
      unfold F;linear_combination logAvg_diff ha hb signOdd,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hl),abs_sub_comm]
    apply (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hl)).trans
    rw [show 2/a=2*(1/a) by ring]
    linarith only [log_ratio hp h₂ hh]
  have hh := logarithmic_variation (F:=F) le_rfl hu (fun {_ _ _} => h _ _ _)
  rw [show F 1=0 by simp [F,logAvg_one],sub_zero,div_one] at hh
  exact hh.trans (by have : 0 < u := by linarith
                     linarith [show 0≤1/u by positivity])

theorem avg_sign_upper (n : ℕ) : avg signOdd n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [hn,avg]
  have h := (avg_tail (by decide : 0<1) hn).1
  have hh : 0≤(1-tot signOdd n)/n := by
    rw [tot_sign];split <;> apply div_nonneg <;> first | norm_num | positivity
  rw [show avg signOdd 1=1 by simp [avg,sign_one],tot_sign 1] at h
  norm_num at h
  linarith

end
end A262954.LogMean

