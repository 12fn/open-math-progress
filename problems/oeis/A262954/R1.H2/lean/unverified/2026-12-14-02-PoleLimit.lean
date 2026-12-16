import BandPole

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

theorem slope_lim (ha : IsUnit a₀) (hu : 0<u) :
    Tendsto (fun t : ℝ => t * poleSum a₀ (1+u*t)) (𝓝[>] 0)
      (𝓝 ((q.totient:ℝ)⁻¹/u)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : Tendsto (fun t : ℝ => 1+u*t) (𝓝[>] 0) (𝓝[≥] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (ht.const_mul u)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact le_add_of_nonneg_right (mul_nonneg hu.le (le_of_lt ht))
  have hv := (pole_cont a₀).tendsto.comp hs
  have hh := (ht.mul hv).add_const ((q.totient:ℝ)⁻¹/u)
  rw [zero_mul,zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0<t at ht
  simp only [Function.comp_apply,pole_eval ha (show 1<1+u*t from lt_add_of_pos_right _ (mul_pos hu ht)),
    add_sub_cancel_left]
  field_simp
  <;> ring

def core (t : ℝ) (n : ℕ) := exp (-t*log n)

def bead (a₀ : ZMod q) (i j : ℕ) (t : ℝ) (n : ℕ) :=
    residueClass a₀ n/(n:ℝ)*(core t n)^(i+1)*(1-core t n)^j

theorem bead_zero (a₀ : ZMod q) (i : ℕ) (t : ℝ) :
    bead a₀ i 0 t = fun n => residueClass a₀ n/(n:ℝ)^(1+↑(i+1:ℕ)*t) := by
  ext n
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [bead,hn,residueClass_apply_zero]
  rw [bead,core,pow_zero,mul_one,Real.rpow_add (by positivity),Real.rpow_one,
    Real.rpow_def_of_pos (by positivity),← Real.exp_nat_mul,
    show (↑(i+1:ℕ):ℝ)*(-t*log n) = -(log n*(↑(i+1:ℕ)*t)) by ring,Real.exp_neg]
  ring

theorem bead_step (a₀ : ZMod q) (i j : ℕ) (t : ℝ) :
    bead a₀ i (j+1) t = fun n => bead a₀ i j t n - bead a₀ (i+1) j t n := by
  ext n
  rw [bead,bead,bead,pow_succ _ j,pow_succ _ (i+1)]
  ring

end
end A262954.LogMean

