import Mathlib

/-!
# A257497: Number of ordered ways to write n as the sum of a term of A257121 and a positive generalized pentagonal number.

Source: https://oeis.org/A257497
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A257497 (Zhi-Wei Sun, Apr 26 2015): a(n) > 0 for all n
> 0, and a(n) = 1 only for n = 1, 54, 84, 87, 109, 174, 252, 344, 1234, 1439, 2924.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 2, 3, 2, 3, 3, 3, 2, 2, 2, ...). `a n` is the number of
  pairs (m, z) with m a term of A257121, z a nonzero integer and n = m + z*(3z-1)/2, i.e. the
  number of ordered ways to write n as the sum of a term of A257121 and a positive generalized
  pentagonal number, as in the OEIS name.
* A257121 is the set of natural numbers m (0 included) such that 9*m + 3*r - 1 and 9*m + 3*r + 1
  are twin primes for some r = 0, 1, 2; this is the helper `T`. For r = 0 and m = 0 the truncated
  value 9*0 + 3*0 - 1 = 0 is not prime, in agreement with -1 not being prime.
* The positive generalized pentagonal numbers are z*(3z-1)/2 with z a nonzero integer (1, 2, 5, 7,
  12, ...); distinct z give distinct values, so counting (m, z) counts the ordered ways. The
  equation is stated in `ℤ` with m and n cast, and the integer division by 2 is exact.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a257497

/-- m is a term of A257121: 9m+3r-1 and 9m+3r+1 are twin primes for some r = 0, 1, 2. -/
def T (m : ℕ) : Prop :=
  ∃ r : ℕ, r ≤ 2 ∧ (9 * m + 3 * r - 1).Prime ∧ (9 * m + 3 * r + 1).Prime

/-- The condition in the name of A257497 on a tuple, for a given n. -/
def P (n : ℕ) (m : ℕ) (z : ℤ) : Prop :=
  T m ∧ z ≠ 0 ∧ (m : ℤ) + z * (3 * z - 1) / 2 = n

/-- A257497: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℤ | P n t.1 t.2}

/-- After the value at -k there is a gap of length 2k+1 to the value at k+1. -/
theorem pentagonal_gap (k z : ℤ) (hk : 0 ≤ k) :
    z * (3 * z - 1) ≤ k * (3 * k + 1) ∨
      k * (3 * k + 1) + 4 * k + 2 ≤ z * (3 * z - 1) := by
  by_cases hz : -k ≤ z ∧ z ≤ k
  · left
    nlinarith [mul_nonneg (show 0 ≤ k + z by omega) (show 0 ≤ 3 * (k - z) + 1 by omega)]
  right
  have h : 0 ≤ (z - k - 1) * (3 * (z + k + 1) - 1) := by
    rcases lt_or_ge k z with h | h
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  linarith

/-- A representation at this point in the gap requires a large first term. -/
theorem lower_bound_of_representation {k m : ℕ} {z : ℤ}
    (h : P (k * (3 * k + 1) / 2 + k) m z) : k ≤ m := by
  have he := h.2.2
  push_cast at he
  have hg := pentagonal_gap (k : ℤ) z (by omega)
  omega

/-- Positivity alone gives unbounded twin primes. -/
theorem twin_primes_of_positivity (h : ∀ n : ℕ, 0 < n → 0 < a n) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 2).Prime := by
  let k := B + 1
  have hk : B < k := Nat.lt_succ_self _
  have ha := h (k * (3 * k + 1) / 2 + k) (by omega)
  unfold a at ha
  obtain ⟨⟨m, z⟩, hrep⟩ := Set.nonempty_of_ncard_ne_zero ha.ne'
  change P (k * (3 * k + 1) / 2 + k) m z at hrep
  have hm := lower_bound_of_representation hrep
  obtain ⟨r, _, hp, hq⟩ := hrep.1
  refine ⟨9 * m + 3 * r - 1, by omega, hp, ?_⟩
  rwa [show 9 * m + 3 * r - 1 + 2 = 9 * m + 3 * r + 1 by omega]

/-- The exact A257497 assertion implies the Twin Prime Conjecture. -/
theorem infinite_twin_primes_of_a257497
    (h : ∀ n : ℕ, 0 < n → ((0 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({1, 54, 84, 87, 109, 174, 252, 344, 1234, 1439, 2924} : Finset ℕ)))) :
    {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hB, hp⟩ := twin_primes_of_positivity (fun n hn => (h n hn).1 hn) B
  exact ⟨p, hp, hB⟩

#print axioms infinite_twin_primes_of_a257497

end OMA.S_oeis_a257497
