import Mathlib

/-! Salvage for OEIS A246779. The definitions are copied verbatim from the statement file so that
this file checks on its own. Writing `f k = ⌊p_k ^ (1 + 1/k)⌋ - p_k` (the "level" of `k`), every
value satisfies `b k ≤ f k - 2` for `k ≥ 2`, with equality exactly at twin primes. -/

namespace OMA.S_oeis_a246779
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)
noncomputable def b (n : ℕ) : ℤ :=
  ⌊((prime n : ℝ) ^ ((1 : ℝ) + 1 / (n : ℝ)))⌋ - (prime (n + 1) : ℤ)
def IsRecordValue (v : ℕ) : Prop :=
  ∃ k, 2 ≤ k ∧ b k = (v : ℤ) ∧ ∀ j, 2 ≤ j → j < k → b j < (v : ℤ)
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsRecordValue (n - 1)
end OMA.S_oeis_a246779

namespace RecordLevels
open OMA.S_oeis_a246779

theorem prime_prime (k : ℕ) : (prime k).Prime := Nat.prime_nth_prime _

theorem prime_lt_succ (k : ℕ) (hk : 1 ≤ k) : prime k < prime (k + 1) := by
  unfold prime
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

theorem two_lt_prime (k : ℕ) (hk : 2 ≤ k) : 2 < prime k := by
  have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < k - 1 by omega)
  rw [Nat.nth_prime_zero_eq_two] at h
  exact h

/-- Consecutive primes from the second on differ by at least two. -/
theorem gap_ge_two (k : ℕ) (hk : 2 ≤ k) : prime k + 2 ≤ prime (k + 1) := by
  have h1 := prime_lt_succ k (by omega)
  have o1 := (prime_prime k).eq_two_or_odd
  have o2 := (prime_prime (k + 1)).eq_two_or_odd
  have t1 := two_lt_prime k hk
  have t2 := two_lt_prime (k + 1) (by omega)
  omega

/-- Every value is at most the level minus two. -/
theorem b_le_level (k : ℕ) (hk : 2 ≤ k) :
    b k ≤ ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) - 2 := by
  have := gap_ge_two k hk
  unfold b
  omega

/-- Equality holds exactly at twin primes. -/
theorem b_eq_level_iff (k : ℕ) (hk : 2 ≤ k) :
    b k = ⌊((prime k : ℝ) ^ ((1 : ℝ) + 1 / (k : ℝ)))⌋ - (prime k : ℤ) - 2 ↔
      prime (k + 1) = prime k + 2 := by
  unfold b
  omega

end RecordLevels
