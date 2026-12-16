import SumLog

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem logarithmic_variation {F : ℝ → ℝ} (hu : 1≤u) (huv : u≤v)
    (hb : ∀ ⦃a b : ℝ⦄ ⦃k : ℕ⦄, u≤a → a≤b → b≤v → cover k a → cover k b →
      |F b-F a| ≤ 4*(1/a-1/b)) :
    |F v-F u| ≤ 4*(1/u-1/v) := by
  suffices ∀ k : ℕ, ∀ b : ℝ, u≤b → b≤v → cover k b →
      |F b-F u| ≤ 4*(1/u-1/b) from
    this _ v huv le_rfl (floor_cover (by linarith))
  intro k
  induction k with
  | zero =>
    intro b h₁ h₂ h₃
    exact hb le_rfl h₁ h₂ ⟨by simp;linarith,h₁.trans h₃.2⟩ h₃
  | succ k ih =>
    intro b h₁ h₂ h₃
    by_cases h : (↑(k+1:ℕ):ℝ)≤u
    · exact hb le_rfl h₁ h₂ ⟨h,h₁.trans h₃.2⟩ h₃
    have ha := le_of_not_ge h
    have hc := h₃.1
    have hf := ih _ ha (hc.trans h₂) (by constructor <;> push_cast <;> linarith)
    have hg := hb ha hc h₂ ⟨le_rfl,by linarith⟩ h₃
    exact (abs_sub_le _ _ _).trans (by linarith only [hf,hg])

theorem defect_bound (hu : 1≤u) (hv : u≤v) :
    |defect v-defect u| ≤ 4*(1/u-1/v) := by
  apply logarithmic_variation hu hv
  intro a b k h₁ h₂ _ ha hb
  have hp : 0<a := by linarith
  have hq := hp.trans_le h₂
  have hh : b≤2*a := by linarith [ha.1,hb.2]
  have hl := log_le_log hp h₂
  have he : |avg oddId k - (log b+log a)/4 - cOdd|≤2/a := by
    have hx := abs_le.mp (avg_odd_near hp ha)
    have hy := abs_le.mp (avg_odd_near hq hb)
    have hz := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hp h₂
    rw [abs_le]
    constructor <;> linarith
  rw [show defect b-defect a = (avg oddId k - (log b+log a)/4 - cOdd)*(log b-log a) by
    unfold defect;linear_combination logAvg_diff ha hb oddId,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
  apply (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hl)).trans
  rw [show 2/a=2*(1/a) by ring]
  linarith only [log_ratio hp h₂ hh]

end
end A262954.LogMean

