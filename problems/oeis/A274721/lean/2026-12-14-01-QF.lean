import QE
namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m i : ℕ} {c a b : GaussianInt} {P : GaussianInt[X]}

theorem ReducedPair.den_bound (h : ReducedPair c a b) (hc : Short n c)
    (hn : 105000000 < n) :
    (102254/100000:ℝ)^n / 2 < mag a := by
  rw [div_lt_iff₀ (by norm_num),mul_comm (mag a)]
  exact (Tilt.mag_floor hc.1 hn).trans_le h.bound

theorem span_obstruction (hc : Short n c) (hn : 105000000 < n)
    (hm : 0 < m) {z : GaussianInt} (hz : z ≠ 0) {k : ℕ}
    (hs : 17^k * z ∈ Ideal.span (ends n m)) :
    ((102254/100000:ℝ)^n / 2)^m < mag z := by
  obtain ⟨a,b,h⟩ := reduced_pair hc
  have e : a^m ∣ z := h.cop_a.pow.dvd_of_dvd_mul_left
    (h.span_dvd hc (by omega) hs)
  obtain ⟨w,hw⟩ := e
  have hw' : w ≠ 0 := fun he => hz (by rw [hw,he,mul_zero])
  rw [hw,mag_mul,show mag (a^m) = mag a ^ m by simp [mag]]
  have lb := h.den_bound hc hn
  apply (pow_lt_pow_left₀ lb (by positivity) hm.ne').trans_le
  exact le_mul_of_one_le_right (by unfold mag; positivity) (mag_lb hw')

def ShortCombination (n : ℕ) : Prop :=
  ∃ (m k : ℕ) (z : GaussianInt), 0 < m ∧ z ≠ 0 ∧
    mag z ≤ ((102254/100000:ℝ)^n / 2)^m ∧ 17^k * z ∈ Ideal.span (ends n m)

theorem no_combination (he : Exception n) : ¬ ShortCombination n := by
  obtain ⟨c,hc⟩ := (criterion he.1).mp he
  rintro ⟨m,k,z,hm,hz,hb,hs⟩
  exact (span_obstruction hc (exception_large he) hm hz hs).not_ge hb

open OMA.S_oeis_a274721

theorem from_combination (cover : ∀ n : ℕ, 105000000 < n → ShortCombination n) :
    ∀ n : ℕ, 1 < n → OMA.S_oeis_a274721.a n = A034939 n ∨ OMA.S_oeis_a274721.a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  exact no_combination e (cover n (exception_large e))

end
end OMA.A274721.Interpolation.SmallPoly
