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
  rw [subst_mul hh, subst_sub hh, hone, subst_mul hh, subst_C, subst_X hh, subst_C] at h
  exact h

lemma momentSeries_cleared (u v : K) (i : ℕ) (q d b : PowerSeries K)
    (hq : constantCoeff q = 0) (he : q*d=b) :
    (d-C (v^3)*b)*(momentSeries u v i).subst q = d*C (u^i*v^(i%3)) := by
  have h := momentSeries_subst_relation u v i q hq
  linear_combination d*h + C (v^3)*((momentSeries u v i).subst q)*he
end
end A264946Proof

namespace A264946Proof
open Filter
open scoped Topology

noncomputable def hyperCoeff (n : ℕ) : ℝ := ((3*n).factorial : ℝ) / (n.factorial : ℝ)^3

lemma hyperCoeff_stirling (n : ℕ) (hn : 0 < n) :
    hyperCoeff n * n / 27^n =
      Real.sqrt 3 / 2 * (Stirling.stirlingSeq (3*n) / Stirling.stirlingSeq n ^ 3) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
  have hs : Real.sqrt (2*(n:ℝ)) ≠ 0 := by positivity
  have hs3 : Real.sqrt (2*(3*(n:ℝ))) = Real.sqrt 3 * Real.sqrt (2*(n:ℝ)) := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 3)]
    congr 1
    ring
  have hp : ((3*(n:ℝ))/Real.exp 1)^(3*n) =
      27^n * ((n:ℝ)/Real.exp 1)^(3*n) := by
    rw [show 3*(n:ℝ)/Real.exp 1 = 3*((n:ℝ)/Real.exp 1) by ring, mul_pow]
    rw [pow_mul]
    norm_num
  have hs_sq : Real.sqrt (2*(n:ℝ))^2 = 2*(n:ℝ) := Real.sq_sqrt (by positivity)
  have hs3_sq : Real.sqrt (3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold hyperCoeff Stirling.stirlingSeq
  push_cast
  rw [hs3, hp]
  rw [pow_mul]
  field_simp
  simp only [← div_pow, ← pow_mul]
  rw [Real.sq_sqrt (by positivity)]
  congr 1 <;> ring

lemma hyperCoeff_limit :
    Tendsto (fun n : ℕ => hyperCoeff n * n / 27^n) atTop
      (𝓝 (Real.sqrt 3 / (2*Real.pi))) := by
  have ht : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 3*n) tendsto_id
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp ht).div
    (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 3) (pow_ne_zero _ hpi)
  have hh := h.const_mul (Real.sqrt 3 / 2)
  have he : Real.sqrt 3 / 2 * (Real.sqrt Real.pi / Real.sqrt Real.pi^3) =
      Real.sqrt 3 / (2*Real.pi) := by
    have hs := Real.sq_sqrt Real.pi_pos.le
    field_simp
    nlinarith
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hyperCoeff_stirling n hn).symm

lemma hyperCoeff_recurrence (n : ℕ) :
    ((n:ℝ)+1)^2 * hyperCoeff (n+1) = 3*(3*n+1)*(3*n+2)*hyperCoeff n := by
  unfold hyperCoeff
  rw [show 3*(n+1) = (3*n+2)+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma hyperCoeff_difference (n : ℕ) :
    ((n:ℝ)+1)*hyperCoeff (n+1) - 27*n*hyperCoeff n = 6*hyperCoeff n/(n+1) := by
  have h := hyperCoeff_recurrence n
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  apply (eq_div_iff hn).mpr
  nlinarith

lemma hyperCoeff_scaled_limit_zero :
    Tendsto (fun n : ℕ => hyperCoeff n / 27^n) atTop (𝓝 0) := by
  have h := hyperCoeff_limit.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def lowerCoeff : ℕ → ℝ
  | 0 => 0
  | n+1 => 6*hyperCoeff n/(n+1)

lemma lowerCoeff_limit :
    Tendsto (fun n : ℕ => lowerCoeff n * n / 27^n) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := hyperCoeff_scaled_limit_zero.const_mul (2/9)
  simp only [mul_zero] at h
  apply h.congr
  intro n
  simp only [lowerCoeff, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

noncomputable def hyperSeries : PowerSeries ℝ := PowerSeries.mk hyperCoeff
noncomputable def hyperTheta : PowerSeries ℝ := PowerSeries.mk (fun n => (n:ℝ)*hyperCoeff n)

lemma hyperTheta_identity :
    (1 - PowerSeries.C 27 * PowerSeries.X) * hyperTheta = PowerSeries.mk lowerCoeff := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [hyperTheta, lowerCoeff]
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      hyperTheta, PowerSeries.coeff_mk, lowerCoeff, Nat.cast_succ]
    simpa only [mul_assoc] using hyperCoeff_difference n

end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

def thetaPS (p : PowerSeries ℝ) : PowerSeries ℝ := X*derivative ℝ p

@[simp] lemma coeff_thetaPS (p : PowerSeries ℝ) (n : ℕ) :
    coeff n (thetaPS p) = (n:ℝ)*coeff n p := by
  cases n with
  | zero => simp [thetaPS]
  | succ n => simp [thetaPS, coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]; ring

lemma hyperTheta_eq : hyperTheta=thetaPS hyperSeries := by
  ext n
  simp [hyperTheta, hyperSeries]

lemma hyperTheta_derivative :
    (1-C 27*X)*derivative ℝ hyperTheta = C 27*hyperTheta+C 6*hyperSeries := by
  ext n
  cases n with
  | zero =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_zero_X_mul,
      coeff_derivative, hyperTheta, hyperSeries, coeff_mk]
    norm_num [hyperCoeff]
  | succ n =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
      coeff_succ_X_mul, coeff_derivative, hyperTheta, hyperSeries, coeff_mk,
      Nat.cast_add, Nat.cast_one]
    have h := hyperCoeff_recurrence (n+1)
    push_cast at h
    nlinarith [h]

lemma subst_thetaPS (p q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    q*thetaPS (p.subst q)=thetaPS q*(thetaPS p).subst q := by
  have hh := HasSubst.of_constantCoeff_zero hq
  unfold thetaPS
  rw [derivative_subst hh, subst_mul hh, subst_X hh]
  ring

lemma subst_hyper_derivative (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    (1-C 27*q)*thetaPS (hyperTheta.subst q) =
      thetaPS q*(C 27*hyperTheta.subst q+C 6*hyperSeries.subst q) := by
  have hh := HasSubst.of_constantCoeff_zero hq
  have h := congrArg (fun p : PowerSeries ℝ => p.subst q) hyperTheta_derivative
  have hone : (1:PowerSeries ℝ).subst q=1 := by rw [←coe_substAlgHom hh,map_one]
  rw [subst_mul hh, subst_sub hh, hone, subst_mul hh, subst_C, subst_X hh,
    subst_add hh, subst_mul hh, subst_C, subst_mul hh, subst_C] at h
  change (1-C 27*q)*(derivative ℝ hyperTheta).subst q =
    C 27*hyperTheta.subst q+C 6*hyperSeries.subst q at h
  unfold thetaPS
  rw [derivative_subst hh]
  change (1-C 27*q)*(X*((derivative ℝ hyperTheta).subst q*derivative ℝ q)) = _
  linear_combination X*derivative ℝ q*h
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
  · have h := cube_generating_identity u v
    rw [cubeDenominator_factor, cubeNumerator_eq_value] at h
    simpa only [map_pow] using h
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 0
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 1
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 2
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 3
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 0
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 1
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 2
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 3
end
end A264946Proof

namespace A264946Proof
open Finset HahnSeries
noncomputable section
abbrev LSeries := LaurentSeries ℝ
instance : CharZero LSeries := charZero_of_injective_ringHom HahnSeries.C_injective

def laurentThetaLinear : LSeries →ₗ[ℝ] LSeries where
  toFun f := ⟨fun n => (n:ℝ)*f.coeff n, f.isPWO_support.mono (by
    intro n hn
    exact fun he => hn (by simp [he]))⟩
  map_add' f g := by ext n; simp [mul_add]
  map_smul' r f := by ext n; simp; ring

@[simp] lemma laurentTheta_coeff (f : LSeries) (n : ℤ) :
    (laurentThetaLinear f).coeff n=(n:ℝ)*f.coeff n := rfl

lemma laurentTheta_support (f : LSeries) : (laurentThetaLinear f).support ⊆ f.support := by
  intro n hn
  exact fun he => hn (by simp [he])

lemma laurentTheta_mul (f g : LSeries) :
    laurentThetaLinear (f*g)=f*laurentThetaLinear g+g*laurentThetaLinear f := by
  rw [mul_comm g (laurentThetaLinear f)]
  ext n
  rw [laurentTheta_coeff, coeff_add, coeff_mul,
    coeff_mul_right' g.isPWO_support (laurentTheta_support g),
    coeff_mul_left' f.isPWO_support (laurentTheta_support f)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' := (Finset.mem_antidiagonal.mp hij).2.2
  simp only [laurentTheta_coeff]
  rw [← hij', Int.cast_add]
  ring

def laurentTheta : Derivation ℝ LSeries LSeries where
  toFun := fun f => laurentThetaLinear f
  map_add' f g := by ext n; simp [mul_add]
  map_smul' c f := by
    change laurentThetaLinear (algebraMap ℝ LSeries c*f)=c • laurentThetaLinear f
    ext n
    simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul]
  map_one_eq_zero' := by ext n; simp [laurentTheta_coeff, HahnSeries.coeff_one]
  leibniz' f g := by
    change laurentThetaLinear (f*g)=f*laurentThetaLinear g+g*laurentThetaLinear f
    exact laurentTheta_mul f g

lemma laurentTheta_single (n : ℤ) (r : ℝ) :
    laurentTheta (single n r) = single n ((n:ℝ)*r) := by
  ext m
  change (m:ℝ)*(single n r : LSeries).coeff m = _
  simp only [coeff_single]
  split_ifs with h <;> simp_all

lemma laurentTheta_X : laurentTheta (HahnSeries.ofPowerSeries ℤ ℝ PowerSeries.X) =
    HahnSeries.ofPowerSeries ℤ ℝ PowerSeries.X := by
  rw [HahnSeries.ofPowerSeries_X, laurentTheta_single]
  norm_num
end
end A264946Proof

namespace A264946Proof
open PowerSeries HahnSeries
noncomputable section

def laurentEmbed : PowerSeries ℝ →+* LSeries := HahnSeries.ofPowerSeries ℤ ℝ
lemma laurentEmbed_injective : Function.Injective laurentEmbed := HahnSeries.ofPowerSeries_injective

lemma laurentTheta_embed (p : PowerSeries ℝ) :
    laurentTheta (laurentEmbed p)=laurentEmbed (thetaPS p) := by
  ext n
  change (n:ℝ)*(laurentEmbed p).coeff n=(laurentEmbed (thetaPS p)).coeff n
  change (n:ℝ)*(p : LSeries).coeff n=((thetaPS p) : LSeries).coeff n
  cases n <;> simp [PowerSeries.coeff_coe, coeff_thetaPS]

lemma laurentEmbed_nonzero (p : PowerSeries ℝ) (hp : p≠0) : laurentEmbed p≠0 := by
  intro h
  apply hp
  apply laurentEmbed_injective
  simpa using h

lemma laurent_hyper_system (q : PowerSeries ℝ) (hq : PowerSeries.constantCoeff q=0) (hqn : q≠0) :
    laurentTheta (laurentEmbed (hyperSeries.subst q)) =
      (laurentTheta (laurentEmbed q)/laurentEmbed q)*laurentEmbed (hyperTheta.subst q) ∧
    laurentTheta (laurentEmbed (hyperTheta.subst q)) =
      (laurentTheta (laurentEmbed q)/laurentEmbed q)*
        (27*laurentEmbed q/(1-27*laurentEmbed q))*
        (laurentEmbed (hyperTheta.subst q)+2/9*laurentEmbed (hyperSeries.subst q)) := by
  have hq0 := laurentEmbed_nonzero q hqn
  have hz : 1-27*laurentEmbed q≠0 := by
    have h := laurentEmbed_nonzero (1-27*q) (series_ne_zero_of_constant_one (by simp [hq]))
    simpa only [map_sub,map_mul,map_one,map_ofNat] using h
  constructor
  · have h := subst_thetaPS hyperSeries q hq
    rw [←hyperTheta_eq] at h
    have hh := congrArg laurentEmbed h
    simp only [map_mul,←laurentTheta_embed] at hh
    apply mul_left_cancel₀ hq0
    rw [hh]
    field_simp
  · have h := congrArg laurentEmbed (subst_hyper_derivative q hq)
    simp only [map_mul,map_add,map_sub,map_one,map_ofNat,←laurentTheta_embed] at h
    have hs : laurentTheta (laurentEmbed (hyperTheta.subst q)) =
        (laurentTheta (laurentEmbed q)*(27*laurentEmbed (hyperTheta.subst q)+6*laurentEmbed (hyperSeries.subst q)))/(1-27*laurentEmbed q) := by
      apply (eq_div_iff hz).mpr
      simpa only [mul_comm] using h
    rw [hs]
    field_simp
    ring
end
end A264946Proof

namespace A264946Proof
variable {K : Type*} [Field K] [Algebra ℝ K]
lemma derivation_ofNat (D : Derivation ℝ K K) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : K)=0 := D.map_natCast n
end A264946Proof

namespace A264946Proof
variable {K : Type*} [Field K]
def pullJ0 (t : K) : K := -2*(t + 1)/(2*t - 1)
def pullJ1 (t : K) : K := -2*(t + 1)*(2*t - 1)*(4*t + 1)/((2*t + 1)*(4*t^2 + 2*t + 1))
def pullK0 (t : K) : K := -27*t^2/((t + 1)^2*(8*t - 1))
def pullK1 (t : K) : K := 27*t^2*(2*t + 1)^2/((t + 1)^2*(2*t - 1)^2*(4*t + 1)^2)
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

def laurentT : LSeries := laurentEmbed X

lemma laurentT_ne_zero : laurentT≠0 := laurentEmbed_nonzero _ X_ne_zero
lemma laurentTheta_t : laurentTheta laurentT=laurentT := laurentTheta_X

lemma laurent_poly_ne (p : PowerSeries ℝ) (hp : constantCoeff p≠0) : laurentEmbed p≠0 := by
  apply laurentEmbed_nonzero
  intro h
  apply hp
  simp [h]

lemma laurent_nonzeros : laurentT+1≠0 ∧ 2*laurentT-1≠0 ∧ 2*laurentT+1≠0 ∧
    4*laurentT+1≠0 ∧ 8*laurentT-1≠0 ∧ 4*laurentT^2+2*laurentT+1≠0 := by
  have h1 := laurent_poly_ne (X+1) (by simp)
  have h2 := laurent_poly_ne (2*X-1) (by norm_num)
  have h3 := laurent_poly_ne (2*X+1) (by simp)
  have h4 := laurent_poly_ne (4*X+1) (by simp)
  have h5 := laurent_poly_ne (8*X-1) (by norm_num)
  have h6 := laurent_poly_ne (4*X^2+2*X+1) (by simp)
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at h1 h2 h3 h4 h5 h6
  exact ⟨h1,h2,h3,h4,h5,h6⟩

lemma laurent_alpha : laurentEmbed alphaPull=laurentT^2/(1-2*laurentT)^3 := by
  have hd : 1-2*laurentT≠0 := by intro h; apply laurent_nonzeros.2.1; linear_combination -h
  apply (eq_div_iff (pow_ne_zero _ hd)).mpr
  have h := congrArg laurentEmbed alphaPull_relation
  simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat, laurentT] using h

lemma laurent_beta : laurentEmbed betaPull =
    laurentT^2*(1+2*laurentT)^2/(1+2*laurentT+4*laurentT^2)^3 := by
  have hA : 1+2*laurentT+4*laurentT^2≠0 := by convert laurent_nonzeros.2.2.2.2.2 using 1 <;> ring
  apply (eq_div_iff (pow_ne_zero _ hA)).mpr
  have h := congrArg laurentEmbed betaPull_relation
  simpa only [baseA,map_mul,map_pow,map_add,map_one,map_ofNat, laurentT] using h

lemma laurent_alpha_nonzero : laurentEmbed alphaPull≠0 := by
  rw [laurent_alpha]
  exact div_ne_zero (pow_ne_zero _ laurentT_ne_zero) (pow_ne_zero _ (by
    intro h; apply laurent_nonzeros.2.1; linear_combination -h))
lemma laurent_beta_nonzero : laurentEmbed betaPull≠0 := by
  rw [laurent_beta]
  apply div_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ laurentT_ne_zero) (pow_ne_zero _ (by simpa [add_comm] using laurent_nonzeros.2.2.1))
  · apply pow_ne_zero
    convert laurent_nonzeros.2.2.2.2.2 using 1 <;> ring

lemma laurent_alpha_J : laurentTheta (laurentEmbed alphaPull)/laurentEmbed alphaPull=pullJ0 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have ht := laurentT_ne_zero
  have dc2 : laurentTheta (2:LSeries)=0 := laurentTheta.map_natCast 2
  rw [laurent_alpha]
  simp only [map_sub,Derivation.leibniz_div,Derivation.leibniz_pow,Derivation.leibniz,
    derivation_ofNat,Derivation.map_one_eq_zero,smul_eq_mul,nsmul_eq_mul,laurentTheta_t,dc2]
  unfold pullJ0
  have hd : 1-laurentT*2≠0 := by intro h; apply h2; linear_combination -h
  have h2n : laurentT*2-1≠0 := by simpa [mul_comm] using h2
  have hd0 : 1-2*laurentT≠0 := by simpa [mul_comm] using hd
  field_simp [ht,hd,hd0,h2,h2n]
  ring

lemma laurent_beta_J : laurentTheta (laurentEmbed betaPull)/laurentEmbed betaPull=pullJ1 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have ht := laurentT_ne_zero
  have dc2 : laurentTheta (2:LSeries)=0 := laurentTheta.map_natCast 2
  have dc4 : laurentTheta (4:LSeries)=0 := laurentTheta.map_natCast 4
  rw [laurent_beta]
  simp only [map_add,Derivation.leibniz_div,Derivation.leibniz_pow,Derivation.leibniz,
    derivation_ofNat,Derivation.map_one_eq_zero,smul_eq_mul,nsmul_eq_mul,laurentTheta_t,dc2]
  simp only [dc4]
  unfold pullJ1
  have he : 1+laurentT*2≠0 := by convert h3 using 1 <;> ring
  have hen : laurentT*2+1≠0 := by simpa [mul_comm] using h3
  have hAn : laurentT*(laurentT*4+2)+1≠0 := by convert hA using 1 <;> ring
  have hA' : 1+laurentT*2+laurentT^2*4≠0 := by convert hA using 1 <;> ring
  have he0 : 1+2*laurentT≠0 := by simpa [mul_comm] using he
  have hA0 : 1+2*laurentT+laurentT^2*4≠0 := by convert hA using 1 <;> ring
  field_simp [ht,he,he0,hen,hAn,hA',hA0]
  ring

lemma laurent_alpha_K : 27*laurentEmbed alphaPull/(1-27*laurentEmbed alphaPull)=pullK0 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  rw [laurent_alpha]
  unfold pullK0
  have hd : 1-laurentT*2≠0 := by intro h; apply h2; linear_combination -h
  have hn : (1-laurentT*2)^3-27*laurentT^2=-(laurentT+1)^2*(8*laurentT-1) := by ring
  field_simp [hd]
  rw [hn]
  have h8n : laurentT*8-1≠0 := by simpa [mul_comm] using h8
  field_simp [h1,h8,h8n] <;> ring

lemma laurent_beta_K : 27*laurentEmbed betaPull/(1-27*laurentEmbed betaPull)=pullK1 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  rw [laurent_beta]
  unfold pullK1
  have hAn : laurentT*(laurentT*4+2)+1≠0 := by convert hA using 1 <;> ring
  have hA0 : 1+laurentT*2+laurentT^2*4≠0 := by convert hA using 1 <;> ring
  have hn : (1+laurentT*2+laurentT^2*4)^3-27*laurentT^2*(1+laurentT*2)^2 =
      (laurentT+1)^2*(2*laurentT-1)^2*(4*laurentT+1)^2 := by ring
  field_simp [hA0,hAn]
  rw [hn]
  have h2n : laurentT*2-1≠0 := by simpa [mul_comm] using h2
  have h4n : laurentT*4+1≠0 := by simpa [mul_comm] using h4
  field_simp [h1,h2,h4,h2n,h4n] <;> ring
end
end A264946Proof
