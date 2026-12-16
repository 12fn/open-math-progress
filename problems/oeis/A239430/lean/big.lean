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


def cutoff (u : ℕ) := if 450 < u ∧ u < 451 * 451 then 450 else u.sqrt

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



def cover (P : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,0)
  | t+1 =>
    let s := cover P t
    let v := advance t s.1
    let row := if v.sqrt * v.sqrt == v then P <<< (t+1) else 0
    (v, s.2.1 ||| row, s.2.2 ||| (s.2.1 &&& row))

def pairAt (n t k : ℕ) : Prop :=
  (0 < k ∧ k < n) ∧ (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k)) ∧ n-k ≤ t

lemma row_spec (p t n : ℕ)
    (h : (if (intervalCount (t+1)).sqrt * (intervalCount (t+1)).sqrt == intervalCount (t+1)
      then (primeBits p).2 <<< (t+1) else 0).testBit n = true) :
    ∃ k, pairAt n (t+1) k ∧ n-k = t+1 := by
  split at h
  · rename_i hs
    simp only [beq_iff_eq] at hs
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl,_,hp⟩ := (primeBits_spec p).2 _ h.2
    have heq : n - (n - (t+1)) = t+1 := by omega
    refine ⟨n-(t+1), ⟨⟨hl, by omega⟩, hp, ?_, heq.le⟩, heq⟩
    rw [heq]
    exact ⟨_, hs.symm⟩
  · simp at h


lemma two_of_pairs {n t u k l : ℕ} (hk : pairAt n t k) (hl : pairAt n u l) (hne : k ≠ l) :
    2 ≤ a n := by
  exact Finset.one_lt_card.mpr
    ⟨k, mem_filter.mpr ⟨mem_Ico.mpr hk.1, hk.2.1, hk.2.2.1⟩, l,
        mem_filter.mpr ⟨mem_Ico.mpr hl.1, hl.2.1, hl.2.2.1⟩, hne⟩

lemma cover_spec (p t : ℕ) :
    let s := cover (primeBits p).2 t
    s.1 = intervalCount t ∧ (∀ n, s.2.1.testBit n = true → ∃ k, pairAt n t k) ∧
    (∀ n, s.2.2.testBit n = true → 2 ≤ a n) := by
  induction t with
  | zero => exact ⟨by simp [cover, intervalCount], by simp [cover], by simp [cover]⟩
  | succ t ih =>
    simp only [cover, ih.1, advance_correct, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_and, Bool.and_eq_true]
    refine ⟨trivial, ?_, ?_⟩
    · rintro n (hold|hnew)
      · obtain ⟨k,hk,hp,hs,ht⟩ := ih.2.1 n hold
        exact ⟨k,hk,hp,hs, ht.trans t.le_succ⟩
      · obtain ⟨k,hk,_⟩ := row_spec p t n hnew
        exact ⟨k,hk⟩
    · rintro n (hold|⟨h1,h2⟩)
      · exact ih.2.2 n hold
      · obtain ⟨k,hk⟩ := ih.2.1 n h1
        obtain ⟨l,hl,he⟩ := row_spec p t n h2
        exact two_of_pairs hk hl (by have := hk.2.2.2; omega)



set_option maxRecDepth 500000 in
set_option maxHeartbeats 100000000 in
theorem prefix_mask :
    ((cover (primeBits 100000).2 11919).2.2 >>> 21) % 2 ^ 99980 = 2 ^ 99980 - 1 ∧
    (primeBits 100000).2.testBit 99952 = true ∧
    (primeBits 100000).2.testBit 99918 = true := by
  decide +kernel


lemma getMask {z n b : ℕ} (hl : 21 ≤ n) (hu : n-21 < b)
    (eq : (z >>> 21) % 2 ^ b = 2 ^ b - 1) : z.testBit n = true := by
  have h := congrArg (fun x : ℕ => x.testBit (n-21)) eq
  change ((z >>> 21) % 2 ^ b).testBit (n-21) = (2 ^ b - 1 : ℕ).testBit (n-21) at h
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.add_sub_of_le hl,
      Nat.testBit_two_pow_sub_one, decide_eq_true (show n-21 < b by omega), Bool.true_and] at h
  exact h

theorem prefix_two {n : ℕ} (hl : 21 ≤ n) (hu : n ≤ 100000) : 2 ≤ a n :=
  (cover_spec 100000 11919).2.2 n (getMask (b := 99980) hl (by omega) prefix_mask.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma small : ∀ n : Fin 21, (4 < n.val → 0 < a n.val) ∧
    (1 ≤ n.val → (a n.val = 1 ↔ n.val ∈ ([5, 6, 20] : List ℕ))) := by
  decide +kernel

theorem initial_range (n : ℕ) (hn : n ≤ 100000) :
    (4 < n → 0 < a n) ∧ (1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ))) := by
  by_cases h : n < 21
  · exact small ⟨n,h⟩
  have := prefix_two (by omega : 21 ≤ n) hn
  simp
  omega

theorem reduce_tail (tail : ∀ n, 100000 < n → 2 ≤ a n) :
    (∀ n : ℕ, 4 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([5, 6, 20] : List ℕ))) := by
  constructor
  · intro n hn
    rcases le_or_gt n 100000 with h|h
    · exact (initial_range n h).1 hn
    · exact lt_of_lt_of_le (by decide) (tail n h)
  · intro n hn
    rcases le_or_gt n 100000 with h|h
    · exact (initial_range n h).2 hn
    · have := tail n h
      simp
      omega




