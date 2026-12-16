import Bits
namespace TernaryBound
open Finset OMA.S_oeis_a240886 OMA.R_oeis_a240886_R1

lemma repeat_bits {p r : ℕ} (hp : 0 < p) (hr : r ≤ p) (k i : ℕ)
    (hi : i < p*k) :
    (gs p k * (2^r - 1)).testBit i = decide (i % p < r) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [gs, add_mul, one_mul, mul_assoc, add_comm, Nat.testBit_two_pow_mul_add _
      (show 2^r - 1 < 2^p by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hr
        have : 1 ≤ 2^r := Nat.one_le_two_pow
        omega)]
    split_ifs with h
    · rw [Nat.testBit_two_pow_sub_one, Nat.mod_eq_of_lt h]
    · rw [Nat.mul_succ] at hi
      rw [ih _ (by omega), ← Nat.mod_eq_sub_mod (by omega : i ≥ p)]

def runs (S p r : ℕ) :=
  (if S < p then 1 else gsF p (S/p+1)) * (2^min S r - 1)

lemma test_runs {S p r i : ℕ} (hp : 0 < p) (hr : r ≤ p) (hi : i < S) :
    (runs S p r).testBit i = decide (i % p < r) := by
  unfold runs
  split_ifs with h
  · rw [one_mul, Nat.testBit_two_pow_sub_one, Nat.mod_eq_of_lt (by omega : i < p)]
    simp [lt_min_iff, hi]
  · rw [min_eq_right (by omega : r ≤ S), gsF_eq hp,
      repeat_bits hp hr _ i (hi.trans (Nat.lt_mul_div_succ S hp))]

def band (a S p r : ℕ) :=
  (2 ^ min S (r - a%p) - 1) ||| (runs S p r <<< min S (p - a%p))

lemma test_band {a S p r i : ℕ} (hp : 0 < p) (hr : r ≤ p) (hi : i < S) :
    (band a S p r).testBit i = decide ((a+i) % p < r) := by
  rw [band, Nat.testBit_lor, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft,
      ← Nat.mod_add_mod]
  have ha := Nat.mod_lt a hp
  by_cases h : a%p + i < p
  · rw [Nat.mod_eq_of_lt h]
    simp [show ¬i ≥ min S (p - a % p) by omega, show i < min S (r - a%p) ↔ a%p+i < r by omega]
  · have h' : p - a%p ≤ i := by omega
    rw [min_eq_right (h'.trans hi.le), test_runs hp hr (by omega),
        Nat.mod_eq_sub_mod (by omega : a%p+i ≥ p), show a%p+i-p = i-(p-a%p) by omega]
    simp [show ¬i < min S (r - a%p) by omega, h']
