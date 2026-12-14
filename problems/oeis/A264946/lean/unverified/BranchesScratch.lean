import Mathlib
namespace A264946Proof
variable {K : Type*} [CommRing K]

set_option maxHeartbeats 2000000 in
theorem cube_recurrence (v r : K) (p : ℕ → K)
    (hp : ∀ n, p (n+3) = v*p (n+1)+2*r*p n) (n : ℕ) :
    (1) * p (n + 10) ^ 3 +
      (-2 * r) * p (n + 9) ^ 3 +
      (-2 * v^3) * p (n + 8) ^ 3 +
      (-24 * r^3) * p (n + 7) ^ 3 +
      (48 * r^4 - 8 * r^2 * v^3 + v^6) * p (n + 6) ^ 3 +
      (-40 * r^3 * v^3 + 2 * r * v^6) * p (n + 5) ^ 3 +
      (192 * r^6 + 32 * r^4 * v^3 - 4 * r^2 * v^6) * p (n + 4) ^ 3 +
      (-384 * r^7 + 160 * r^5 * v^3 - 8 * r^3 * v^6) * p (n + 3) ^ 3 +
      (64 * r^6 * v^3) * p (n + 2) ^ 3 +
      (-512 * r^9 + 128 * r^7 * v^3) * p (n + 1) ^ 3 +
      (1024 * r^10) * p (n + 0) ^ 3 = 0 := by
  have h3 := hp (n+0)
  have h4 := hp (n+1)
  have h5 := hp (n+2)
  have h6 := hp (n+3)
  have h7 := hp (n+4)
  have h8 := hp (n+5)
  have h9 := hp (n+6)
  have h10 := hp (n+7)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at h3 h4 h5 h6 h7 h8 h9 h10
  rw [h10, h9, h8, h7, h6, h5, h4, h3]
  ring
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
variable {K : Type*} [CommRing K]

def doubledRow (u v : K) : ℕ → K
  | 0 => 3
  | 1 => 2*u
  | 2 => 4*v
  | n+3 => v*doubledRow u v (n+1)+2*doubledRow u v n

def cubeDenominator (v : K) : PowerSeries K :=
  C (1)*X^0 +
    C (-2)*X^1 +
    C (-2*v^3)*X^2 +
    C (-24)*X^3 +
    C (v^6 - 8*v^3 + 48)*X^4 +
    C (2*v^6 - 40*v^3)*X^5 +
    C (-4*v^6 + 32*v^3 + 192)*X^6 +
    C (-8*v^6 + 160*v^3 - 384)*X^7 +
    C (64*v^3)*X^8 +
    C (128*v^3 - 512)*X^9 +
    C (1024)*X^10

def cubeNumerator (u v : K) : PowerSeries K :=
  C (27)*X^0 +
    C (8*u^3 - 54)*X^1 +
    C (-16*u^3 + 10*v^3)*X^2 +
    C (-8*u^3*v^3 + 72*u^2*v^2 + 216*u*v - 128*v^3 - 432)*X^3 +
    C (-16*u^3*v^3 - 128*u^3 + 48*u^2*v^2 + 192*u*v^4 - 432*u*v - 37*v^6 - 216*v^3 + 864)*X^4 +
    C (-64*u^3*v^3 + 256*u^3 + 24*u^2*v^5 - 384*u^2*v^2 + 360*u*v^4 - 74*v^6 - 304*v^3)*X^5 +
    C (-128*u^3*v^3 + 48*u^2*v^5 + 576*u^2*v^2 - 48*u*v^4 - 1728*u*v - 44*v^6 + 176*v^3 + 1728)*X^6 +
    C (512*u^3 - 1536*u^2*v^2 + 672*u*v^4 + 3456*u*v - 88*v^6 - 864*v^3 - 3456)*X^7 +
    C (-1024*u^3 + 768*u^2*v^2 - 192*u*v^4 + 64*v^3)*X^8 +
    C (-128*v^3)*X^9

lemma cubeDenominator_factor (v : K) : cubeDenominator v =
    (1-2*X)*((1-2*X)^3-C (v^3)*X^2)*
      ((1+2*X+4*X^2)^3-C (v^3)*X^2*(1+2*X)^2) := by
  simp only [cubeDenominator, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  ring

set_option maxHeartbeats 4000000 in
lemma cube_generating_identity (u v : K) :
    cubeDenominator v * mk (fun n => doubledRow u v n ^ 3) = cubeNumerator u v := by
  ext n
  by_cases hn : n < 10
  · interval_cases n <;>
      simp only [cubeDenominator, cubeNumerator, add_mul, mul_assoc, map_add, coeff_C_mul,
        coeff_X_pow_mul', coeff_mk, coeff_X_pow] <;> norm_num [doubledRow] <;> ring
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+10 := ⟨n-10, by omega⟩
    have h := cube_recurrence v (1:K) (doubledRow u v) (fun _ => by simp only [doubledRow, mul_one]) m
    simp only [pow_one, one_pow, mul_one, Nat.add_zero, one_mul] at h
    simp only [cubeDenominator, cubeNumerator, add_mul, mul_assoc, map_add, coeff_C_mul,
      coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    simp only [show 0 ≤ m+10 by omega, show 1 ≤ m+10 by omega, show 2 ≤ m+10 by omega, show 3 ≤ m+10 by omega, show 4 ≤ m+10 by omega, show 5 ≤ m+10 by omega, show 6 ≤ m+10 by omega, show 7 ≤ m+10 by omega, show 8 ≤ m+10 by omega, show 9 ≤ m+10 by omega, show 10 ≤ m+10 by omega, if_true, show ¬m+10=0 by omega, show ¬m+10=1 by omega, show ¬m+10=2 by omega, show ¬m+10=3 by omega, show ¬m+10=4 by omega, show ¬m+10=5 by omega, show ¬m+10=6 by omega, show ¬m+10=7 by omega, show ¬m+10=8 by omega, show ¬m+10=9 by omega, if_false, mul_zero, add_zero, show m+10-0=m+10 by omega, show m+10-1=m+9 by omega, show m+10-2=m+8 by omega, show m+10-3=m+7 by omega, show m+10-4=m+6 by omega, show m+10-5=m+5 by omega, show m+10-6=m+4 by omega, show m+10-7=m+3 by omega, show m+10-8=m+2 by omega, show m+10-9=m+1 by omega, show m+10-10=m+0 by omega]
    convert h using 1 <;> ring
end
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]
def cubeNumeratorValue (u v t : K) : K := -128*t^9*v^3 - 1024*t^8*u^3 + 768*t^8*u^2*v^2 - 192*t^8*u*v^4 + 64*t^8*v^3 + 512*t^7*u^3 - 1536*t^7*u^2*v^2 + 672*t^7*u*v^4 + 3456*t^7*u*v - 88*t^7*v^6 - 864*t^7*v^3 - 3456*t^7 - 128*t^6*u^3*v^3 + 48*t^6*u^2*v^5 + 576*t^6*u^2*v^2 - 48*t^6*u*v^4 - 1728*t^6*u*v - 44*t^6*v^6 + 176*t^6*v^3 + 1728*t^6 - 64*t^5*u^3*v^3 + 256*t^5*u^3 + 24*t^5*u^2*v^5 - 384*t^5*u^2*v^2 + 360*t^5*u*v^4 - 74*t^5*v^6 - 304*t^5*v^3 - 16*t^4*u^3*v^3 - 128*t^4*u^3 + 48*t^4*u^2*v^2 + 192*t^4*u*v^4 - 432*t^4*u*v - 37*t^4*v^6 - 216*t^4*v^3 + 864*t^4 - 8*t^3*u^3*v^3 + 72*t^3*u^2*v^2 + 216*t^3*u*v - 128*t^3*v^3 - 432*t^3 - 16*t^2*u^3 + 10*t^2*v^3 + 8*t*u^3 - 54*t + 27
def partialE (t : K) : K := (1 - 2*t)^3*(t + 1)^2*(2*t + 1)*(4*t^2 + 2*t + 1)^3
def partialQ (t : K) : K := (1 - 2*t)^2*(t + 1)^2*(-44*t^2 - 37)*(4*t^2 + 2*t + 1)^3
def partialA0 (t : K) : K := -2*(1 - 2*t)^2*(t - 2)^3*(2*t + 1)*(4*t^2 + 2*t + 1)^3
def partialA1 (t : K) : K := 6*t*(1 - 2*t)*(t - 2)^2*(2*t + 1)*(4*t^2 + 2*t + 1)^3
def partialA2 (t : K) : K := -6*t^2*(t - 2)*(2*t + 1)*(4*t^2 + 2*t + 1)^3
def partialA3 (t : K) : K := 2*t*(1 - 2*t)^2*(2*t + 1)*(4*t^2 + 2*t + 1)^3
def partialB0 (t : K) : K := 6*(1 - 2*t)^2*(2*t^2 + t + 2)^2*(4*t^2 + 2*t + 1)^2*(8*t^2 + 7*t + 2)
def partialB1 (t : K) : K := 6*t*(1 - 2*t)^2*(2*t + 1)*(2*t^2 + t + 2)*(4*t^2 + 2*t + 1)*(4*t^3 - 12*t^2 - 9*t - 2)
def partialB2 (t : K) : K := -6*t^2*(1 - 2*t)^2*(2*t + 1)^2*(8*t^3 + 3*t + 2)
def partialB3 (t : K) : K := 6*t*(1 - 2*t)^2*(2*t + 1)^2*(4*t^2 + 2*t + 1)^2

set_option maxHeartbeats 5000000 in
lemma partial_numerator_identity (u v t : K) :
  partialE t*cubeNumeratorValue u v t =
    (1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*partialQ t +
    (1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*(1-2*t)^3*
      (partialA0 t+partialA1 t*u*v+partialA2 t*u^2*v^2+partialA3 t*u^3) +
    (1-2*t)*((1-2*t)^3-v^3*t^2)*(1+2*t+4*t^2)^3*
      (partialB0 t+partialB1 t*u*v+partialB2 t*u^2*v^2+partialB3 t*u^3) := by
  dsimp [partialE, cubeNumeratorValue, partialQ, partialA0,partialA1,partialA2,partialA3,
    partialB0,partialB1,partialB2,partialB3]
  ring

lemma cubeNumerator_eq_value (u v : K) : cubeNumerator u v =
    cubeNumeratorValue (PowerSeries.C u) (PowerSeries.C v) PowerSeries.X := by
  simp only [cubeNumerator, cubeNumeratorValue, map_add, map_sub, map_mul, map_pow,
    map_ofNat, map_one, map_neg]
  ring
end
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]

set_option maxHeartbeats 5000000 in
lemma partial_decomposition (u v t s f0 f1 f2 f3 g0 g1 g2 g3 : K)
    (hd : IsUnit ((1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)))
    (hs : (1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*s = cubeNumeratorValue u v t)
    (hf0 : ((1-2*t)^3-v^3*t^2)*f0=(1-2*t)^3)
    (hf1 : ((1-2*t)^3-v^3*t^2)*f1=(1-2*t)^3*u*v)
    (hf2 : ((1-2*t)^3-v^3*t^2)*f2=(1-2*t)^3*u^2*v^2)
    (hf3 : ((1-2*t)^3-v^3*t^2)*f3=(1-2*t)^3*u^3)
    (hg0 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g0=(1+2*t+4*t^2)^3)
    (hg1 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g1=(1+2*t+4*t^2)^3*u*v)
    (hg2 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g2=(1+2*t+4*t^2)^3*u^2*v^2)
    (hg3 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g3=(1+2*t+4*t^2)^3*u^3) :
    partialE t*s = partialQ t + partialA0 t*f0 + partialA1 t*f1 + partialA2 t*f2 + partialA3 t*f3 +
      partialB0 t*g0 + partialB1 t*g1 + partialB2 t*g2 + partialB3 t*g3 := by
  apply hd.mul_left_cancel
  calc
    _ = partialE t*((1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*s) := by ring
    _ = partialE t*cubeNumeratorValue u v t := by rw [hs]
    _ = _ := by
      rw [partial_numerator_identity]
      linear_combination
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA0 t*hf0 +
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA1 t*hf1 +
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA2 t*hf2 +
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA3 t*hf3 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB0 t*hg0 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB1 t*hg1 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB2 t*hg2 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB3 t*hg3
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
variable {K : Type*} [CommRing K]

def momentSeries (u v : K) (i : ℕ) : PowerSeries K :=
  mk (fun m => u^i*v^(3*m+i%3))

lemma momentSeries_relation (u v : K) (i : ℕ) :
    (1-C (v^3)*X)*momentSeries u v i = C (u^i*v^(i%3)) := by
  ext n
  cases n with
  | zero => simp [momentSeries]
  | succ n =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul,
      momentSeries, coeff_mk, coeff_C, Nat.succ_ne_zero, if_false]
    rw [show 3*(n+1)+i%3=(3*n+i%3)+3 by omega, pow_add]
    ring

lemma momentSeries_subst_relation (u v : K) (i : ℕ) (q : PowerSeries K)
    (hq : constantCoeff q = 0) :
    (1-C (v^3)*q)*(momentSeries u v i).subst q = C (u^i*v^(i%3)) := by
  have h := congrArg (fun p : PowerSeries K => p.subst q) (momentSeries_relation u v i)
  have hh := HasSubst.of_constantCoeff_zero hq
  have hone : (1:PowerSeries K).subst q=1 := by rw [← coe_substAlgHom hh, map_one]
  simpa only [subst_mul hh, subst_sub hh, subst_C, subst_X hh, hone, C_apply] using h

lemma momentSeries_cleared (u v : K) (i : ℕ) (q d b : PowerSeries K)
    (hq : constantCoeff q = 0) (he : q*d=b) :
    (d-C (v^3)*b)*(momentSeries u v i).subst q = d*C (u^i*v^(i%3)) := by
  have h := momentSeries_subst_relation u v i q hq
  linear_combination d*h + C (v^3)*((momentSeries u v i).subst q)*he
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

private abbrev PS := PowerSeries ℝ
noncomputable def negLogSeries : PS := mk (fun n => (n:ℝ)⁻¹)

lemma negLogSeries_constant : constantCoeff negLogSeries = 0 := by
  simp [negLogSeries, ← coeff_zero_eq_constantCoeff_apply]

lemma negLogSeries_derivative : (1-X) * derivative ℝ negLogSeries = 1 := by
  rw [sub_mul, one_mul]
  ext n
  cases n with
  | zero =>
    simp only [map_sub, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, map_one, sub_zero]
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [coeff_derivative, negLogSeries]
  | succ n =>
    simp only [map_sub, coeff_succ_X_mul, coeff_derivative, negLogSeries, coeff_mk,
      coeff_one, Nat.succ_ne_zero, if_false]
    have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
    have hn2 : (n:ℝ)+1+1 ≠ 0 := by positivity
    simp [hn1, hn2]

lemma negLog_subst_derivative (q : PS) (hq : constantCoeff q = 0) :
    (1-q) * derivative ℝ (negLogSeries.subst q) = derivative ℝ q := by
  have hq' : HasSubst q := HasSubst.of_constantCoeff_zero hq
  have hh := congrArg (substAlgHom hq') negLogSeries_derivative
  simp only [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at hh
  rw [derivative_subst hq', ← mul_assoc, hh, one_mul]

lemma linear_negLog_derivative (a : ℝ) :
    (1-C a*X) * derivative ℝ (negLogSeries.subst (C a*X)) = C a := by
  have h := negLog_subst_derivative (C a*X) (by simp)
  simpa using h

lemma series_ne_zero_of_constant_one {f : PS} (h : constantCoeff f = 1) : f ≠ 0 := by
  intro he
  rw [he, map_zero] at h
  norm_num at h

lemma negLog_alpha (q : PS) (hq0 : constantCoeff q = 0)
    (hq : q*(1-2*X)^3 = 27*X^2) :
    negLogSeries.subst q = negLogSeries.subst (8*X) +
      2*negLogSeries.subst (-X) - 3*negLogSeries.subst (2*X) := by
  have hd := negLog_subst_derivative q hq0
  have he := congrArg (derivative ℝ) hq
  have hd2 : derivative ℝ (2:PS) = 0 := (derivative ℝ).map_natCast 2
  have hd3 : derivative ℝ (3:PS) = 0 := (derivative ℝ).map_natCast 3
  have hd27 : derivative ℝ (27:PS) = 0 := (derivative ℝ).map_natCast 27
  simp [derivative_pow, Derivation.leibniz, hd2, hd27] at he
  have hf : (1-q)*(1-2*X)^3 = (1-8*X)*(1+X)^2 := by
    linear_combination -hq
  have hn1 : (1+X : PS) ≠ 0 := series_ne_zero_of_constant_one (by simp)
  have hnT : ((1-8*X)*(1+X)*(1-2*X) : PS) ≠ 0 :=
    series_ne_zero_of_constant_one (by simp)
  have hder : derivative ℝ (negLogSeries.subst q) * ((1-8*X)*(1+X)*(1-2*X)) = 54*X := by
    apply mul_right_cancel₀ hn1
    linear_combination (1-2*X)^4*hd + (1-2*X)*he + 6*hq -
      derivative ℝ (negLogSeries.subst q)*(1-2*X)*hf
  have h8 := linear_negLog_derivative 8
  have hm := linear_negLog_derivative (-1)
  have h2 := linear_negLog_derivative 2
  have hc8 : C (8:ℝ) = (8:PS) := map_natCast _ 8
  have hc2 : C (2:ℝ) = (2:PS) := map_natCast _ 2
  rw [hc8] at h8
  rw [hc2] at h2
  norm_num at hm
  have hright : derivative ℝ (negLogSeries.subst (8*X) +
      2*negLogSeries.subst (-X) - 3*negLogSeries.subst (2*X)) *
      ((1-8*X)*(1+X)*(1-2*X)) = 54*X := by
    simp [Derivation.leibniz, hd2, hd3]
    linear_combination (1+X)*(1-2*X)*h8 + 2*(1-8*X)*(1-2*X)*hm -
      3*(1-8*X)*(1+X)*h2
  apply derivative.ext (mul_right_cancel₀ hnT (hder.trans hright.symm))
  have hc : ∀ q : PS, constantCoeff q = 0 → constantCoeff (negLogSeries.subst q) = 0 := by
    intro q hq
    exact constantCoeff_subst_eq_zero hq negLogSeries negLogSeries_constant
  simp [hc q hq0, hc (8*X) (by simp), hc (-X) (by simp), hc (2*X) (by simp)]
end
end A264946Proof

namespace A264946Proof
open PowerSeries Finset Filter
open scoped Topology
noncomputable section

abbrev PSReal := PowerSeries ℝ

def geomTwo : PSReal := rescale 2 (invOneSubPow ℝ 1).val
def alphaNorm : PSReal := 27*X^2*geomTwo^3

lemma geomTwo_pow (m : ℕ) : geomTwo^m = rescale 2 (invOneSubPow ℝ m).val := by
  induction m with
  | zero => simp [invOneSubPow_zero]
  | succ m ih =>
    rw [pow_succ, ih]
    unfold geomTwo
    rw [← map_mul, ← Units.val_mul, ← invOneSubPow_add]

lemma geomTwo_inverse : geomTwo*(1-2*X) = 1 := by
  have h := congrArg (rescale (2:ℝ)) (invOneSubPow ℝ 1).val_inv
  have hc : C (2:ℝ) = (2:PSReal) := map_natCast _ 2
  rw [map_mul, map_one] at h
  simp only [invOneSubPow_inv_eq_one_sub_pow, map_pow, pow_one, map_sub, map_one, rescale_X, hc] at h
  exact h

lemma alphaNorm_constant : constantCoeff alphaNorm = 0 := by simp [alphaNorm]

lemma alphaNorm_relation : alphaNorm*(1-2*X)^3 = 27*X^2 := by
  calc
    _ = 27*X^2*(geomTwo*(1-2*X))^3 := by unfold alphaNorm; ring
    _ = _ := by rw [geomTwo_inverse]; ring

lemma alphaNorm_pow_shift (m n : ℕ) (hm : 0 < m) :
    coeff (n+2*m) (alphaNorm^m) =
      (27:ℝ)^m * 2^n * ((3*m-1+n).choose (3*m-1) : ℝ) := by
  have hh : 0 < 3*m := by omega
  unfold alphaNorm
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  rw [geomTwo_pow, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ (3*m) hh]
  have hc : (27:PSReal)^m = C ((27:ℝ)^m) := by rw [map_pow]; congr 1
  rw [hc]
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul, coeff_rescale, coeff_mk]
  ring

lemma alphaNorm_coeff_nonneg (n m : ℕ) : 0 ≤ coeff n (alphaNorm^m) := by
  by_cases hm : m = 0
  · subst m
    simp only [pow_zero, coeff_one]
    split_ifs <;> norm_num
  by_cases hn : 2*m ≤ n
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+2*m := ⟨n-2*m, by omega⟩
    rw [alphaNorm_pow_shift m k (by omega)]
    positivity
  · have hp : alphaNorm^m = (27:PSReal)^m * (X^(2*m)*geomTwo^(3*m)) := by
      unfold alphaNorm
      simp only [mul_pow, ← pow_mul]
      ring
    rw [hp]
    have hc : (27:PSReal)^m = C ((27:ℝ)^m) := by rw [map_pow]; congr 1
    rw [hc, coeff_C_mul, coeff_X_pow_mul', if_neg hn, mul_zero]

lemma coeff_subst_range (f q : PSReal) (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (f.subst q) = ∑ m ∈ range (n+1), coeff m f * coeff n (q^m) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hq)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro m hm
  by_contra hn
  have hmn : n < m := by simpa using hn
  have he : coeff n (q^m) = 0 := coeff_of_lt_order _
    ((show (n:ℕ∞) < m by exact_mod_cast hmn).trans_le (le_order_pow_of_constantCoeff_eq_zero m hq))
  exact hm (by simp [he])

lemma coeff_linear_negLog (a : ℝ) (n : ℕ) :
    coeff n (negLogSeries.subst (C a*X)) = a^n/(n:ℝ) := by
  have h := rescale_eq_subst a negLogSeries
  rw [smul_eq_C_mul] at h
  rw [← h, coeff_rescale]
  simp [negLogSeries, div_eq_mul_inv]

lemma coeff_negLog_alphaNorm (n : ℕ) :
    coeff n (negLogSeries.subst alphaNorm) =
      ((8:ℝ)^n+2*(-1)^n-3*2^n)/(n:ℝ) := by
  rw [negLog_alpha alphaNorm alphaNorm_constant alphaNorm_relation]
  have hc8 : C (8:ℝ) = (8:PSReal) := map_natCast _ 8
  have hc2 : C (2:ℝ) = (2:PSReal) := map_natCast _ 2
  have hcm : C (-1:ℝ)*X = (-X:PSReal) := by simp
  have hc3 : C (3:ℝ) = (3:PSReal) := map_natCast _ 3
  rw [← hc8, ← hc2, ← hc3, ← hcm]
  simp only [map_sub, map_add, coeff_C_mul, coeff_linear_negLog]
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

def alphaPull : PowerSeries ℝ := X^2*geomTwo^3
def baseA : PowerSeries ℝ := 1+2*X+4*X^2
def betaPull : PowerSeries ℝ := X^2*(1+2*X)^2*(baseA⁻¹)^3

lemma alphaPull_constant : constantCoeff alphaPull = 0 := by simp [alphaPull]
lemma betaPull_constant : constantCoeff betaPull = 0 := by simp [betaPull]
lemma alphaPull_relation : alphaPull*(1-2*X)^3=X^2 := by
  unfold alphaPull
  calc
    _ = X^2*(geomTwo*(1-2*X))^3 := by ring
    _ = _ := by rw [geomTwo_inverse]; ring
lemma betaPull_relation : betaPull*baseA^3=X^2*(1+2*X)^2 := by
  unfold betaPull
  calc
    _ = X^2*(1+2*X)^2*(baseA⁻¹*baseA)^3 := by ring
    _ = _ := by rw [PowerSeries.inv_mul_cancel _ (by simp [baseA])]; ring

variable {K : Type*} [CommRing K] [Algebra ℝ K]

lemma map_constant_zero (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    constantCoeff (q.map (algebraMap ℝ K))=0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hq, map_zero]

lemma alphaMoment_relation (u v : K) (i : ℕ) :
    ((1-2*X)^3-C (v^3)*X^2)*
      (momentSeries u v i).subst (alphaPull.map (algebraMap ℝ K)) =
      (1-2*X)^3*C (u^i*v^(i%3)) := by
  apply momentSeries_cleared
  · exact map_constant_zero _ alphaPull_constant
  · have h := congrArg (PowerSeries.map (algebraMap ℝ K)) alphaPull_relation
    simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat, map_X] using h

lemma betaMoment_relation (u v : K) (i : ℕ) :
    ((1+2*X+4*X^2)^3-C (v^3)*X^2*(1+2*X)^2)*
      (momentSeries u v i).subst (betaPull.map (algebraMap ℝ K)) =
      (1+2*X+4*X^2)^3*C (u^i*v^(i%3)) := by
  have h := momentSeries_cleared u v i (betaPull.map (algebraMap ℝ K))
    ((1+2*X+4*X^2)^3) (X^2*(1+2*X)^2) (map_constant_zero _ betaPull_constant) (by
      have h := congrArg (PowerSeries.map (algebraMap ℝ K)) betaPull_relation
      simpa only [baseA, map_mul, map_pow, map_add, map_one, map_ofNat, map_X] using h)
  simpa only [mul_assoc] using h

set_option maxHeartbeats 5000000 in
lemma cube_partial_decomposition (u v : K) :
    partialE X * mk (fun n => doubledRow u v n^3) =
      partialQ X +
      partialA0 X*(momentSeries u v 0).subst (alphaPull.map (algebraMap ℝ K)) +
      partialA1 X*(momentSeries u v 1).subst (alphaPull.map (algebraMap ℝ K)) +
      partialA2 X*(momentSeries u v 2).subst (alphaPull.map (algebraMap ℝ K)) +
      partialA3 X*(momentSeries u v 3).subst (alphaPull.map (algebraMap ℝ K)) +
      partialB0 X*(momentSeries u v 0).subst (betaPull.map (algebraMap ℝ K)) +
      partialB1 X*(momentSeries u v 1).subst (betaPull.map (algebraMap ℝ K)) +
      partialB2 X*(momentSeries u v 2).subst (betaPull.map (algebraMap ℝ K)) +
      partialB3 X*(momentSeries u v 3).subst (betaPull.map (algebraMap ℝ K)) := by
  apply partial_decomposition (C u) (C v) X
  · apply isUnit_iff_constantCoeff.mpr
    simp
  · simpa only [← cubeDenominator_factor, ← cubeNumerator_eq_value, ← map_pow] using cube_generating_identity u v
  all_goals first
    | simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 0
    | simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 1
    | simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 2
    | simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 3
    | simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 0
    | simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 1
    | simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 2
    | simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 3
end
end A264946Proof
