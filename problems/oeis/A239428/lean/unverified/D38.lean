import D37
namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


noncomputable def rest (K Y : ℕ) (P : Finset ℕ) :=
  ∏ p ∈ primes K Y \ P, unitFactor p

theorem rest_pos (K Y : ℕ) (P : Finset ℕ) : 0 < rest K Y P :=
  prod_pos fun _ h => unit_pos (prime_info.mp (mem_sdiff.mp h).1).1

theorem product {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) :
    (base K*log Y*rest K Y P)^4 ≤ ∏ p ∈ P, (1+Translates.v 4 p) := by
  have hp (p) (h : p ∈ P) : 2*4 < p := hk.trans_lt (prime_info.mp (hs h)).2.1
  have h₀ : 0 ≤ ∏ p ∈ P, (1+Translates.v 4 p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (Translates.v_bounds (by decide) (hp p h)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+Translates.v 4 p)) * (∏ p ∈ P, unitFactor p)^4 := by
    rw [← prod_pow,← prod_mul_distrib]
    exact one_le_prod fun p h => Translates.bernoulli (hp p h)
  have h₂ : base Y = rest K Y P * (∏ p ∈ P, unitFactor p) * base K := by
    rw [rest,prod_sdiff hs]
    exact (prod_sdiff (Nat.primesLE_mono hy) (f := unitFactor)).symm
  have h₃ := base_log Y (by omega)
  have hl : base K*log Y*rest K Y P*(∏ p ∈ P, unitFactor p) ≤ 1 := by
    rw [h₂] at h₃
    linarith only [h₃]
  have hu := base_pos K
  have hv := rest_pos K Y P
  have hw := Real.log_natCast_nonneg Y
  have hh := pow_le_pow_left₀ (show 0 ≤ base K*log Y*rest K Y P*(∏ p ∈ P, unitFactor p)
    from mul_nonneg (by positivity) (prod_nonneg fun _ h =>
      (unit_pos (prime_info.mp (hs h)).1).le)) hl 4
  rw [mul_pow (base K*log Y*rest K Y P),one_pow] at hh
  linarith only [mul_le_mul_of_nonneg_left hh h₀,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (base K*log Y*rest K Y P)^4 by positivity)]

end A239428.Moment
