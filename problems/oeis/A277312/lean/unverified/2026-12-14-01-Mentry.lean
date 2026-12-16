import Mlight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma band_size {R Y k p d : ℕ} {c : ℝ} (hc : 1/3 ≤ c) (hc' : c ≤ 2/3)
    (hr : 2 ≤ R) (hs : scale p = R)
    (hx : 10000*(R:ℝ)^2 ≤ Real.log (sizeR R)) (hp : p < k)
    (ht : p ∉ tinyOutputs R Y) (hy : k ≤ Y) (hY : 2*p ≤ Y)
    (hd : |Real.log d - c*Real.log k| ≤ (R:ℝ)^2) :
    Real.log (sizeR R)/128 ≤ Real.log d ∧
      |Real.log d - c*Real.log Y| ≤ 20 * (R:ℝ)^2 := by
  have hk : 0 < k := by omega
  have hy0 : 0 < Y := by omega
  have hr' : (2:ℝ) ≤ R := by exact_mod_cast hr
  have h₁ : Real.log Y ≤ Real.log k + 20*R := by
    have hf : (Y:ℝ) / Real.exp (20*R) ≤ k := by
      apply le_of_lt
      apply (Nat.lt_floor_add_one _).trans_le
      rw [tinyOutputs,mem_range,not_lt] at ht
      exact_mod_cast (show ⌊(Y:ℝ) / Real.exp (20*R)⌋₊ + 1 ≤ k by omega)
    rw [div_le_iff₀ (by positivity)] at hf
    have hl := Real.log_le_log (by positivity) hf
    rwa [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hl
  have h₂ := Real.log_le_log (by positivity : (0:ℝ) < k) (Nat.cast_le.mpr hy)
  have hr0 : 1 ≤ R := by omega
  have h₃ : Real.log (sizeR R) ≤ 32*Real.log Y := by
    have h0 : 0 < sizeR (R-1) := by have := block_lower hr0; have := level_ge R; omega
    exact (adjacent_log hr0).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr ((scale_lt hs hr0).le.trans hY)))
      (by norm_num))
  have h₄ := mul_le_mul_of_nonneg_right hc (log_nat_nonneg Y)
  have h₅ := mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr h₂)
  have h₆ := mul_nonneg (show 0 ≤ c by linarith) (sub_nonneg.mpr h₂)
  have h₇ := mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg R : (0:ℝ) ≤ R)
  rw [abs_le] at hd
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [hd.1,hd.2,h₁,h₃,h₄,h₅,h₆,h₇,hx,sq_nonneg (R:ℝ)]

lemma cap_omega {R p k : ℕ} (hp : 2 < p) (hs : scale p = R)
    (hw : |(k.primeFactors.card:ℝ) - Real.log (Real.log p)| ≤ 1/10 * Real.log (Real.log p)) :
    (2:ℝ)^k.primeFactors.card ≤ Dcap R := by
  have h0 := scale_le p
  rw [hs] at h0
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hl : Real.log (Real.log p) ≤ logScale R :=
    Real.log_le_log hlog (Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (show p ≤ sizeR R by omega)))
  rw [Dcap,← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  linarith only [(abs_le.mp hw).2,hl,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α:=ℝ) k.primeFactors.card),le_logScale R,Nat.cast_nonneg (α:=ℝ) R]
#print axioms band_size
#print axioms cap_omega
end OMA.A277312
