import BaseLog

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def forecast (f : AF) (X : ℕ) := ∑ d∈Icc 1 X,f d/d*kernel X d

theorem baseline_conv (f : AF) (X : ℕ) :
    forecast f X = ∑ e∈Icc 1 X, (f*plus) e/e * baseline X e := by
  have hh := conv_sum (f*plus) base (fun n => kernel X n/n) X
  rw [mul_assoc,mul_comm plus base,base_inv,mul_one] at hh
  unfold forecast
  refine Eq.trans ?_ (hh.trans ?_)
  · exact sum_congr rfl fun d _ => by ring
  apply sum_congr rfl
  intro e _
  rw [baseline,mul_sum]
  exact sum_congr rfl fun d _ => by push_cast;ring

theorem forecast_positive (hf : f.IsMultiplicative) (hx : 0<X)
    (hn : ∀ p k : ℕ, p.Prime → 0<k → 0≤(f*plus) (p^k)) :
    1/6 ≤ forecast f X := by
  have hm := hf.mul plus_mult
  rw [baseline_conv]
  have hh (e) (he : e∈Icc 1 X) : 0≤(f*plus) e/e * baseline X e := by
    obtain ⟨hp,hl⟩ := mem_Icc.mp he
    exact mul_nonneg (div_nonneg (af_nonneg hm hn _) (Nat.cast_nonneg _))
      ((by norm_num : (0:ℝ)≤1/6).trans (baseline_low hp hl))
  apply le_trans _ (single_le_sum hh (mem_Icc.mpr ⟨le_rfl,hx⟩))
  rw [hm.1,Nat.cast_one,div_one,one_mul]
  exact baseline_low (by decide) hx

end
end A262954.LogMean

