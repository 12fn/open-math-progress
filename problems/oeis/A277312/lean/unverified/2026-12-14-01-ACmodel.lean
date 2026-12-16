import ACsmall
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


set_option maxRecDepth 5000 in
lemma largeChains_est (B : ℕ) :
    ∀ᶠ R : ℕ in atTop,
      (B:ℝ)*mass (largeChains (sizeR R) (R^3)) ≤ mass (Icc 1 (sizeR R)) := by
  filter_upwards [ap_initial,eventually_ge_atTop 1,
    eventually_ge_atTop (B*100*bandBase)] with R h hr hb
  have h1 : (B:ℝ)*100*bandBase ≤ R := by exact_mod_cast hb
  have h2 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have h3 : (B:ℝ)*100*bandBase ≤ (R:ℝ)^2 := by nlinarith
  have hu := largeChains_mass (pow_pos hr 3) (by positivity) h
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_pow,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h3
    (mul_nonneg (mass_nonneg (Icc 1 (sizeR R))) (Nat.cast_nonneg (α:=ℝ) R))]

lemma model_reverse {B : ℕ} (hb : 0 < B) :
    ∀ᶠ R : ℕ in atTop, (B:ℝ)*(Real.log (sizeR R) - modelTotal (sizeR R)) ≤
      5 * Real.log (sizeR R) := by
  filter_upwards [largeChains_est B,smallRetained_est B,
    size_tendsto.eventually (eventually_ge_atTop 1),
    log_size_top.eventually (eventually_ge_atTop 1)] with R hc hs hx hl
  have h1 := mul_le_mul_of_nonneg_left (unpack_mass hx (R^3) B) (Nat.cast_nonneg (α:=ℝ) B)
  have h2 := largeSquares_mass (sizeR R) hb
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at h2
  linarith only [hc,hs,hl,h1,h2,(mass_sides hx).2]
#print axioms model_reverse

end OMA.A277312
