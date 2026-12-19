import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace AndrewsUncu
open Polynomial Finset

/-- Truncating the product at the indicated part size. -/
noncomputable def series : ℕ → ℕ[X]
  | 0 => 1
  | s+1 => series s * (1 + X^(s+1))^2

noncomputable def A (t : ℕ) := (series t).coeff t
noncomputable def EO (t : ℕ) := if t % 2 = 0 then A (t/2) else 0
noncomputable def a (s : ℕ) := if s % 12 = 1 then A (s/12) else 0

lemma stable (t n : ℕ) (h : t ≤ n) : (series n).coeff t = A t := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have aux (p : ℕ[X]) : (p * (1 + X^(n+1))).coeff t = p.coeff t := by
      rw [mul_add, mul_one, coeff_add, coeff_mul_X_pow', if_neg (by omega), add_zero]
    rw [series, sq, ← mul_assoc, aux, aux, ih]

lemma mass (n : ℕ) : (series n).eval 1 = 4^n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    simp only [series, eval_mul, eval_pow, eval_add, eval_one, eval_X, one_pow, ih]
    rw [pow_succ 4]
    rfl

/-- A coefficient of a natural polynomial is the digit of its evaluation
    when the sum of the coefficients is smaller than the base. -/
lemma digit (p : ℕ[X]) (b j : ℕ) (hb : p.eval 1 < b) :
    p.eval b / b^j % b = p.coeff j := by
  have pos : 0 < b := Nat.zero_lt_of_lt hb
  have small (i : ℕ) : p.coeff i < b := by
    apply lt_of_le_of_lt _ hb
    rw [eval_eq_sum_range' (n := p.natDegree + i + 1) (by omega)]
    simp only [one_pow, mul_one]
    exact single_le_sum (f := p.coeff) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  let S (k : ℕ) := ∑ i ∈ range k, p.coeff i * b^i
  have step (k : ℕ) : S (k+1) = S k + p.coeff k * b^k := sum_range_succ _ _
  have short (k : ℕ) : S k < b^k := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      rw [step, pow_succ, mul_comm (b^k) b]
      have le := Nat.mul_le_mul_right (b^k) (small k)
      rw [Nat.succ_mul] at le
      omega
  have high (k : ℕ) (hk : j+1 ≤ k) : S k ≡ S (j+1) [MOD b^(j+1)] := by
    induction k, hk using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ k hk ih =>
      rw [step]
      have ht : p.coeff k * b^k ≡ 0 [MOD b^(j+1)] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow b hk) _)
      simpa only [add_zero] using ih.add ht
  let k := p.natDegree + j + 1
  have he : p.eval b = S k := eval_eq_sum_range' (by unfold k; omega) b
  unfold Nat.ModEq at high
  rw [he, ← Nat.mod_mul_right_div_self, ← pow_succ, (high k (by unfold k; omega)),
      Nat.mod_eq_of_lt (short _), step, Nat.add_mul_div_right _ _ (Nat.pow_pos pos),
      Nat.div_eq_of_lt (short _), zero_add]

def base : ℕ := 2^400

def packed : ℕ → ℕ
  | 0 => 1
  | s+1 => (packed s * (1 + base^(s+1))^2) % base^193

lemma packed_correct (s : ℕ) : packed s ≡ (series s).eval base [MOD base^193] := by
  induction s with
  | zero => simp [series, packed, Nat.ModEq]
  | succ s ih =>
    rw [series, packed, eval_mul, eval_pow, eval_add, eval_one, eval_pow, eval_X]
    exact (Nat.mod_modEq _ _).trans (ih.mul_right _)

def readDigit (t : ℕ) := packed 192 / base^t % base

theorem read_correct (t : ℕ) (ht : t ≤ 192) : readDigit t = A t := by
  have lt : (series 192).eval 1 < base := by rw [mass]; decide +kernel
  have red := (packed_correct 192).of_dvd (pow_dvd_pow base (show t+1 ≤ 193 by omega))
  unfold Nat.ModEq at red
  rw [← stable t 192 ht, ← digit _ base t lt, readDigit,
      ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ, red]

def readShift (s : ℕ) := if s % 12 = 1 then readDigit (s/12) else 0

lemma shift_correct (s : ℕ) (hs : s ≤ 48*48) : readShift s = a s := by
  simp only [readShift, a, read_correct (s/12) (by omega)]

#print axioms read_correct
end AndrewsUncu
