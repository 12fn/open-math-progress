import Mathlib

/-!
# A prime count and a square count in two summand intervals

Source: https://oeis.org/A239430 (Zhi-Wei Sun)
Credit: @pyaf
-/

namespace OMA.S_oeis_a239430

/-- Number of primes in the interval (k, 2k]. -/
def intervalCount (k : ℕ) : ℕ := Nat.primeCounting (2 * k) - Nat.primeCounting k

/-- A239430, indexed from 1. The two summands have distinct roles. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter fun k =>
    (intervalCount k).Prime ∧ IsSquare (intervalCount (n - k))).card

end OMA.S_oeis_a239430
open OMA.S_oeis_a239430
namespace A239430
open Nat Finset

def inc (u : ℕ) := if u.Prime then 1 else 0

lemma pi_step (n : ℕ) : primeCounting (n+1) = primeCounting n + inc (n+1) :=
  count_succ Nat.Prime (n+1)

lemma step (n : ℕ) :
    intervalCount (n+1) + inc (n+1) =
      intervalCount n + inc (2*n+1) + (if n = 0 then 1 else 0) := by
  by_cases hn : n = 0
  · subst n
    decide
  have h : inc (2*n+1+1) = 0 := by
    rw [show 2*n+1+1 = 2*(n+1) by omega, inc,
      if_neg (Nat.not_prime_mul (by decide) (by omega))]
  have hl := monotone_primeCounting (show n ≤ 2*n by omega)
  have hu := monotone_primeCounting (show n+1 ≤ 2*n+1+1 by omega)
  unfold intervalCount
  rw [show 2*(n+1) = 2*n+1+1 by omega, pi_step (2*n+1), pi_step (2*n),
      pi_step n, h, if_neg hn]
  rw [pi_step (2*n+1), pi_step (2*n), pi_step n, h] at hu
  omega


def cutoff (u : ℕ) := if 160 < u ∧ u < 161 * 161 then 160 else u.sqrt

def isp (u : ℕ) : Bool :=
  (2 ≤ u) && (Nat.gcd u (cutoff u).factorial == 1)

lemma isp_iff (u : ℕ) : isp u = true ↔ u.Prime := by
  simp only [isp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
  by_cases h : 2 ≤ u
  · have hcut : u.sqrt ≤ cutoff u ∧ cutoff u < u := by
      unfold cutoff
      split
      · rename_i hp
        exact ⟨by have := Nat.sqrt_lt.mpr hp.2; omega, hp.1⟩
      · exact ⟨le_rfl, Nat.sqrt_lt_self h⟩
    rw [and_iff_right h, Nat.coprime_factorial_iff (by omega)]
    constructor
    · intro hl
      by_contra hnp
      have hh : u.minFac ≤ u.sqrt := le_sqrt.mpr
        ((Nat.le_div_iff_mul_le (Nat.minFac_pos u)).mp (Nat.minFac_le_div (by omega) hnp))
      omega
    · intro hp
      rw [hp.minFac_eq]; exact hcut.2
  · simp [h, show ¬ u.Prime from fun hp => h hp.two_le]


def advance (t v : ℕ) :=
  if t = 0 then 1 else v + (isp (2*t+1)).toNat - (isp (t+1)).toNat

lemma isp_inc (n : ℕ) : (isp n).toNat = inc n := by
  unfold inc
  split
  · rename_i h
    rw [(isp_iff n).mpr h]; rfl
  · rename_i h
    rw [Bool.eq_false_iff.mpr (mt (isp_iff n).mp h)]; rfl

lemma advance_correct (t : ℕ) : advance t (intervalCount t) = intervalCount (t+1) := by
  by_cases ht : t = 0
  · subst t; decide
  have h := step t
  rw [if_neg ht] at h
  rw [advance, if_neg ht, isp_inc, isp_inc]
  omega

def primeBits : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | t+1 =>
    let s := primeBits t
    let v := advance t s.1
    (v, if isp v then s.2 ||| (1 <<< (t+1)) else s.2)

lemma primeBits_spec (t : ℕ) : (primeBits t).1 = intervalCount t ∧
    ∀ k, (primeBits t).2.testBit k = true →
      0 < k ∧ k ≤ t ∧ (intervalCount k).Prime := by
  induction t with
  | zero => exact ⟨by decide, by simp [primeBits]⟩
  | succ t ih =>
    simp only [primeBits, ih.1, advance_correct]
    refine ⟨trivial, ?_⟩
    intro k
    split
    · rename_i h
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft]
      rintro (hk | hk)
      · exact (ih.2 k hk).imp_right fun hl => ⟨hl.1.trans t.le_succ, hl.2⟩
      · simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hk
        subst k
        exact ⟨by omega, le_rfl, (isp_iff _).mp h⟩
    · intro hk
      obtain ⟨h1,h2,h3⟩ := ih.2 k hk
      exact ⟨h1, by omega,h3⟩


set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
example : (primeBits 10000).2 % 32 = 16 := by decide +kernel
