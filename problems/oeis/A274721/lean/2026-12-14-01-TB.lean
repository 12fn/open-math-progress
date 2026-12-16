import TA
namespace OMA.A274721.Interpolation.Combination
noncomputable section
open Polynomial
variable {n d h s r k l D : ℕ} {c : GaussianInt} {P Q : ℂ[X]}

def small (n : ℕ) : Set ℂ[X] := {P | ∃ d : ℕ, IntegralAt n d P ∧ P.natDegree ≤ d ∧
  weight P d n < (Real.sqrt 17 ^ n)^d}

def relations (n : ℕ) := Ideal.span (small n)

theorem c_ne (hc : Short n c) : c ≠ 0 := by
  intro he
  have h := hc.1
  simp [he] at h

theorem nonvanish (hc : Short n c) (hn : 1 < n)
    (hp : IntegralAt n d P) (hd : P.natDegree ≤ d)
    (hz : P.eval (delta n c) ≠ 0) :
    (Real.sqrt 17 ^ n)^d ≤ weight P d n := by
  have ne := c_ne hc
  obtain ⟨u,hu⟩ := hp c ne
  have nu : u ≠ 0 := by
    intro he
    rw [he,map_zero] at hu
    have hι : ι c ≠ 0 := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr ne
    exact (mul_ne_zero (pow_ne_zero _ hι) hz) hu.symm
  have du := congrArg norm (delta_identity n hc.1)
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat] at du
  apply le_trans _ (weight_bound hd (norm_nonneg _) (length_bound hc hn) du)
  have hu' : 1 ≤ ‖ι u‖ := mag_lb nu
  rw [hu,norm_mul,norm_pow] at hu'
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq,mul_pow]
  exact (le_mul_of_one_le_right (by positivity) hu').trans_eq (by ring)

theorem vanishing (hc : Short n c) (hn : 1 < n) (hp : P ∈ relations n) :
    P.eval (delta n c) = 0 := by
  have h : relations n ≤ RingHom.ker (evalRingHom (delta n c)) := by
    apply Ideal.span_le.mpr
    rintro Q ⟨d,hq,hd,hw⟩
    change Q.eval (delta n c) = 0
    exact Classical.byContradiction fun hz => hw.not_ge (nonvanish hc hn hq hd hz)
  exact h hp

theorem excludes_power (hc : Short n c) (hn : 1 < n) (h : ℕ) :
    (X : ℂ[X])^h ∉ relations n := by
  intro e
  have hh := vanishing hc hn e
  rw [eval_pow,eval_X] at hh
  have ne : delta n c ≠ 0 := by
    intro he
    have := delta_identity n hc.1
    simp [he] at this
  exact pow_ne_zero _ ne hh

end
end OMA.A274721.Interpolation.Combination
