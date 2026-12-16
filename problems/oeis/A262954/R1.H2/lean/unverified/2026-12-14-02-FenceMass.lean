import FenceBound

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

variable {c₀ : ℝ}

theorem scale_pos (hc : 0<c₀) :
    Tendsto (fun Z : ℕ => c₀/log Z) atTop (𝓝[>] 0) := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa [div_eq_mul_inv] using h.inv_tendsto_atTop.const_mul c₀,?_⟩
  filter_upwards [eventually_gt_atTop 1] with Z hZ
  exact div_pos hc (log_pos (by exact_mod_cast hZ))

theorem ap_mass (ha : IsUnit a₀) (hl : L<H) :
    ∃ v : ℝ, 0<v ∧ ∀ᶠ Z : ℕ in atTop, v*log Z≤apTotal a₀ Z L H := by
  obtain ⟨c₀,u,f⟩ := fence_exists hl
  obtain ⟨j,v,hv,hj⟩ := trial_floor ha f.high
  have hc := f.pos
  refine ⟨v/c₀,div_pos hv hc,?_⟩
  filter_upwards [(scale_pos hc).eventually hj,eventually_gt_atTop 1] with Z hh hz
  have hp := log_pos (show (1:ℝ)<Z by exact_mod_cast hz)
  have he := hh.trans (mul_le_mul_of_nonneg_left (f.total hz a₀ j) (div_pos hc hp).le)
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at he
  rw [div_mul_eq_mul_div,div_le_iff₀ hc,mul_comm (apTotal ..)]
  exact he

def apPrimes (a₀ : ZMod q) (Z L H : ℕ) :=
    (Ioc (Z^L) (Z^H)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q)=a₀)

theorem ap_upper (a₀ : ZMod q) (hz : 1<Z) (L H : ℕ) :
    apTotal a₀ Z L H ≤ SplitSieve.surplus +
      H*log Z * ∑ p∈apPrimes a₀ Z L H,(1:ℝ)/p := by
  apply le_trans _ (add_le_add_left (SplitSieve.extra_sum (Ioc (Z^L) (Z^H))) _)
  rw [apTotal,apPrimes,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hn' : 0<n := lt_of_le_of_lt (by omega : 0≤Z^L) (mem_Ioc.mp hn).1
  have hv := residueClass_le a₀ n
  rw [SplitSieve.extra]
  by_cases hp : n.Prime
  · rw [if_pos hp,zero_div,zero_add]
    split
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hv
      have hl := log_le_log (show (0:ℝ)<n by positivity) (Nat.cast_le.mpr (mem_Ioc.mp hn).2)
      rw [Nat.cast_pow,log_pow] at hl
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hv.trans hl) (by positivity)
    next h =>
      have hh : (n:ZMod q)≠a₀ := fun he => h ⟨hp,he⟩
      simp [residueClass,Set.indicator,hh]
  rw [if_neg hp,if_neg (fun h => hp h.1),mul_zero,add_zero]
  exact div_le_div_of_nonneg_right hv (by positivity)

end
end A262954.LogMean

