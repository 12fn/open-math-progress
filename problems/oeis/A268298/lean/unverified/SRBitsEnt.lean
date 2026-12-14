import SRBits
open Finset OMA.S_oeis_a268298
namespace A268298

def bitsEntropyLo (K n a b : ℕ) : ℤ :=
  (b:ℤ)*logBitsLo K n b - (a:ℤ)*logBitsHi K n a - ((b-a:ℕ):ℤ)*logBitsHi K n (b-a)

def bitsEntropyHi (K n a b : ℕ) : ℤ :=
  (b:ℤ)*logBitsHi K n b - (a:ℤ)*logBitsLo K n a - ((b-a:ℕ):ℤ)*logBitsLo K n (b-a)

lemma bits_entropy_lo {K a b : ℕ} (hk : 0<K) (ha : 0<a) (hb : a<b) (n : ℕ) :
    (bitsEntropyLo K n a b:ℝ)*Real.log 2 ≤ 2^n*binEntropy a b := by
  have h1 := mul_le_mul_of_nonneg_left (log_bits_lo hk (ha.trans hb) n) (Nat.cast_nonneg (α:=ℝ) b)
  have h2 := mul_le_mul_of_nonneg_left (log_bits_hi hk ha n) (Nat.cast_nonneg (α:=ℝ) a)
  have h3 := mul_le_mul_of_nonneg_left (log_bits_hi hk (Nat.sub_pos_of_lt hb) n)
    (Nat.cast_nonneg (α:=ℝ) (b-a))
  rw [Nat.cast_sub hb.le] at h3
  unfold bitsEntropyLo binEntropy
  push_cast [Nat.cast_sub hb.le]
  linarith only [h1,h2,h3]

lemma bits_entropy_hi {K a b : ℕ} (hk : 0<K) (ha : 0<a) (hb : a<b) (n : ℕ) :
    2^n*binEntropy a b ≤ (bitsEntropyHi K n a b:ℝ)*Real.log 2 := by
  have h1 := mul_le_mul_of_nonneg_left (log_bits_hi hk (ha.trans hb) n) (Nat.cast_nonneg (α:=ℝ) b)
  have h2 := mul_le_mul_of_nonneg_left (log_bits_lo hk ha n) (Nat.cast_nonneg (α:=ℝ) a)
  have h3 := mul_le_mul_of_nonneg_left (log_bits_lo hk (Nat.sub_pos_of_lt hb) n)
    (Nat.cast_nonneg (α:=ℝ) (b-a))
  rw [Nat.cast_sub hb.le] at h3
  unfold bitsEntropyHi binEntropy
  push_cast [Nat.cast_sub hb.le]
  linarith only [h1,h2,h3]

def bitsCert (K n p x y r : ℕ) : Prop :=
  bitsEntropyHi K n x (p*y) - bitsEntropyLo K n y (p*x) ≤ (2:ℤ)^n*r ∧
  bitsEntropyHi K n y (p*x) - bitsEntropyLo K n x (p*y) ≤ (2:ℤ)^n*r

set_option maxHeartbeats 3000000 in
lemma sr_cert311 : bitsCert (2^80) 40 311 10000000 3089231176 100 := by
  unfold bitsCert
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma sr_cert347 : bitsCert (2^80) 40 347 10000000 3449247685 100 := by
  unfold bitsCert
  decide +kernel

lemma entropy_upper_cert {K n a b c d r : ℕ} (hk : 0<K)
    (ha : 0<a) (hb : a<b) (hc : 0<c) (hd : c<d)
    (hu : bitsEntropyHi K n a b - bitsEntropyLo K n c d ≤ (2:ℤ)^n*r) :
    binEntropy a b - binEntropy c d ≤ (r:ℝ) := by
  have hu' : (bitsEntropyHi K n a b:ℝ) - bitsEntropyLo K n c d ≤ (2:ℝ)^n*r := by
    exact_mod_cast hu
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^n)).mp
  calc
    _ ≤ ((bitsEntropyHi K n a b:ℝ) - bitsEntropyLo K n c d)*Real.log 2 := by
      rw [mul_sub,sub_mul]
      exact sub_le_sub (bits_entropy_hi hk ha hb n) (bits_entropy_lo hk hc hd n)
    _ ≤ (2:ℝ)^n*r*Real.log 2 := mul_le_mul_of_nonneg_right hu' (by linarith [Real.log_two_gt_d9])
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

lemma entropy_abs_cert {K n p x y r : ℕ} (hk : 0<K) (ha : 0<x) (hb : x<p*y)
    (hc : 0<y) (hd : y<p*x) (h : bitsCert K n p x y r) :
    |entDiff 1 p x y| ≤ (r:ℝ) := by
  have h1 := entropy_upper_cert hk ha hb hc hd h.1
  have h2 := entropy_upper_cert hk hc hd ha hb h.2
  simp only [Nat.cast_mul] at h1 h2
  simp only [entDiff,one_mul]
  exact abs_le.mpr ⟨by linarith,h1⟩
