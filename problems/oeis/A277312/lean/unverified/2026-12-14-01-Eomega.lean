import Enormal
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma concentration_calc {x t L M E : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (_hL : 0 ≤ L)
    (he : E + 99 ≤ t^2*L) (hl : L-2 ≤ M) (hu : M ≤ L+14)
    (h1 : x*t ≤ (t+t^2)*M + E) (h2 : x*(-t) ≤ (-t+(-t)^2)*M + E) :
    |x-L| ≤ (2*t)*L := by
  have hsq : t^2 ≤ 1 := pow_le_one₀ ht.le ht'
  have ha := mul_le_mul_of_nonneg_left hu ht.le
  have hb := mul_le_mul_of_nonneg_left hl ht.le
  have hc := mul_le_mul_of_nonneg_left hu (sq_nonneg t)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith only [h2,hb,hc,he,hsq,ht']
  · apply le_of_mul_le_mul_left _ ht
    linarith only [h1,ha,hc,he,hsq,ht']

theorem omega_normal {ε : ℝ} (hε : 0 < ε) :
    Regular fun _ p => ∀ k < p^2, k - carmichael k = p →
      |(k.primeFactors.card:ℝ) - Real.log (Real.log p)| ≤ ε * Real.log (Real.log p) := by
  let t := min 1 (ε/2)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht' : t ≤ 1 := min_le_left .. 
  have hat : |t| ≤ 1 := by rwa [abs_of_pos ht]
  have hant : |-t| ≤ 1 := by rwa [abs_neg]
  apply ((omega_moment t hat).and (omega_moment (-t) hant)).imp
  filter_upwards [eventually_ge_atTop 1,log_error (c:=t^2) (by positivity) 100]
    with R hr hlog p _ hs hh k hk he
  obtain ⟨hL,hl,hu⟩ := mass_compare hr hs
  have hL0 := (Nat.cast_nonneg R).trans hL
  have hE : 10 * Real.log R + 1 + 99 ≤ t^2 * Real.log (Real.log p) := by
    linarith only [hlog,mul_le_mul_of_nonneg_left hL (sq_nonneg t)]
  exact (concentration_calc (x:=(k.primeFactors.card:ℝ)) ht ht' hL0 hE hl hu (by simpa only [add_assoc] using hh.1 k hk he) (by simpa only [add_assoc] using hh.2 k hk he)).trans
    (mul_le_mul_of_nonneg_right (by linarith [show t ≤ ε/2 from min_le_right ..]) hL0)
#print axioms omega_normal
end OMA.A277312
