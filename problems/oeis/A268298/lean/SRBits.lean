import SRFront
open Finset OMA.S_oeis_a268298
namespace A268298

def bitStep (K x : ℕ) : ℕ := if 2*K*K ≤ x*x then 1 else 0

def logFloorBits (K : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => 2^n * bitStep K x + logFloorBits K n (x*x/(K*2^bitStep K x))

lemma bit_step_valid {K x : ℕ} (hx : K ≤ x) :
    K*(K*2^bitStep K x) ≤ x*x := by
  unfold bitStep
  split <;> simp <;> nlinarith

lemma log_bits_bound {K : ℕ} (hk : 0<K) (n x : ℕ) (hx : K ≤ x) :
    (logFloorBits K n x:ℝ)*Real.log 2 ≤ 2^n*(Real.log x - Real.log K) := by
  induction n generalizing x with
  | zero =>
    simpa [logFloorBits] using sub_nonneg.mpr (Real.log_le_log (by positivity : 0<(K:ℝ))
      (show (K:ℝ) ≤ x by exact_mod_cast hx))
  | succ n ih =>
    let b := bitStep K x
    let y := x*x/(K*2^b)
    have hy : K ≤ y := (Nat.le_div_iff_mul_le (by positivity : 0<K*2^b)).mpr (bit_step_valid hx)
    have h1 : (y:ℝ)*(K*2^b) ≤ (x:ℝ)*x := by exact_mod_cast Nat.div_mul_le_self (x*x) (K*2^b)
    have hy' : 0 < y := lt_of_lt_of_le hk hy
    have hx' : 0 < x := lt_of_lt_of_le hk hx
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_pow,Real.log_mul (by positivity) (by positivity)] at h2
    rw [logFloorBits,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    change ((2:ℝ)^n*b + logFloorBits K n y)*_ ≤ _
    linarith only [ih y hy,mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2^n)]

lemma log_bits_ratio {K A B : ℕ} (hk : 0<K) (hb : 0<B) (ha : B ≤ A) (n : ℕ) :
    (logFloorBits K n (K*A/B):ℝ)*Real.log 2 ≤ 2^n*(Real.log A - Real.log B) := by
  let x := K*A/B
  have hx : K ≤ x := (Nat.le_div_iff_mul_le hb).mpr (Nat.mul_le_mul_left _ ha)
  have hx' := hk.trans_le hx
  have ha' := hb.trans_le ha
  have h : (x:ℝ)*B ≤ (K:ℝ)*A := by exact_mod_cast Nat.div_mul_le_self (K*A) B
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at hl
  exact (log_bits_bound hk n x hx).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

def logBitsLo (K n A : ℕ) : ℤ :=
  2^n*(A.log2:ℤ) + logFloorBits K n (K*A/2^A.log2)

def logBitsHi (K n A : ℕ) : ℤ :=
  2^n*((A.log2:ℤ)+1) - logFloorBits K n (K*2^(A.log2+1)/A)

lemma log_bits_lo {K A : ℕ} (hk : 0<K) (ha : 0<A) (n : ℕ) :
    (logBitsLo K n A:ℝ)*Real.log 2 ≤ 2^n*Real.log A := by
  have h := log_bits_ratio hk (by positivity) (Nat.log2_self_le ha.ne') n
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  unfold logBitsLo
  push_cast
  linarith only [h]

lemma log_bits_hi {K A : ℕ} (hk : 0<K) (ha : 0<A) (n : ℕ) :
    2^n*Real.log A ≤ (logBitsHi K n A:ℝ)*Real.log 2 := by
  have h := log_bits_ratio hk ha Nat.lt_log2_self.le n
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,Nat.cast_add,Nat.cast_one] at h
  unfold logBitsHi
  push_cast
  linarith only [h]
