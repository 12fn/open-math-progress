import FenceMass

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open Filter Topology
open ArithmeticFunction.vonMangoldt
variable [NeZero q] {a₀ : ZMod q}

theorem log_limit : Tendsto (fun Z : ℕ => log Z) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem ap_recip (ha : IsUnit a₀) (hl : L<H) :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ Z : ℕ in atTop, v≤∑ p∈apPrimes a₀ Z L H,(1:ℝ)/p := by
  obtain ⟨v,hv,hm⟩ := ap_mass ha hl
  have hp : 0<H := by omega
  refine ⟨v/(2*H),by positivity,?_⟩
  filter_upwards [hm,eventually_gt_atTop 1,
    log_limit.eventually (eventually_ge_atTop (2*SplitSieve.surplus/v))] with Z h hz he
  have hl' := log_pos (show (1:ℝ)<Z by exact_mod_cast hz)
  have hh := h.trans (ap_upper a₀ hz L H)
  have ht : 2*SplitSieve.surplus≤log Z*v := (div_le_iff₀ hv).mp he
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hl'
  linarith only [hh,ht]

theorem ap_grow (ha : IsUnit a₀) (hl : L<H) (v : ℝ) :
    ∀ᶠ Z : ℕ in atTop, v≤log Z * ∑ p∈apPrimes a₀ Z L H,(1:ℝ)/p := by
  obtain ⟨u,hu,h⟩ := ap_recip ha hl
  filter_upwards [h,log_limit.eventually (eventually_ge_atTop (max (v/u) 0))] with Z hz he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp he
  exact ((div_le_iff₀ hu).mp h₁).trans (mul_le_mul_of_nonneg_left hz h₂)

end
end A262954.LogMean

