import Mathlib

-- Definitions and target proposition copied verbatim from statements/oeis-a005843.lean.
-- Target is a proposition, not an assumed theorem.
namespace OMA.S_oeis_a005843

/-- A005843(n): the nonnegative even numbers, a(n) = 2n. -/
def a (n : ℕ) : ℕ := 2 * n

/-- S(n): the n-th alternating partial sum of A005843, sum_{k=1..n} (-1)^(k-1) * 2k. -/
def altSum (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * (a k : ℤ)

/-- A052928(m): the even numbers repeated, 2 * floor(m/2). -/
def A052928 (m : ℕ) : ℕ := 2 * (m / 2)

/-- A002378(n): the oblong numbers, n(n+1). -/
def A002378 (n : ℕ) : ℕ := n * (n + 1)

/-- A008794(m): the squares repeated, floor(m/2)^2. -/
def A008794 (m : ℕ) : ℕ := (m / 2) ^ 2

/-- The primes `p` for which `2n = p + q` with `q` prime: A020482(n) is the greatest of them. -/
def goldbachPrimes (n : ℕ) : Set ℕ := {p | p.Prime ∧ ∃ q, q.Prime ∧ p + q = 2 * n}

/-- The primes `p` in a decomposition `2n = p + q` into two odd primes: A002373(n) is the
least of them. -/
def oddGoldbachPrimes (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ Odd p ∧ ∃ q, q.Prime ∧ Odd q ∧ p + q = 2 * n}

def Target : Prop :=
    -- Conjecture 1 (Desbiaux, corrected by Fried): S(n) = (-1)^(n+1) * A052928(n+1).
    (∀ n : ℕ, 1 ≤ n → altSum n = (-1 : ℤ) ^ (n + 1) * (A052928 (n + 1) : ℤ)) ∧
    -- Conjecture 2 (Desbiaux, corrected by Fried): A002378(n) - 2 * (2 * A008794(n+1)) = -S(n).
    (∀ n : ℕ, 1 ≤ n →
      (A002378 n : ℤ) - 2 * (2 * (A008794 (n + 1) : ℤ)) = -altSum n) ∧
    -- Conjecture 3 (Selcoe): for n > 2, A020482(n) and A002373(n) exist and
    -- a(n) = A020482(n) + A002373(n).
    (∀ n : ℕ, 2 < n →
      ∃ g s : ℕ, IsGreatest (goldbachPrimes n) g ∧ IsLeast (oddGoldbachPrimes n) s ∧
        a n = g + s)

theorem target_implies_prime_pairs (h : Target) :
    ∀ n : ℕ, 2 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  intro n hn
  obtain ⟨g, s, hg, hs, hsum⟩ := h.2.2 n hn
  obtain ⟨hgp, q, hqp, hpair⟩ := hg.1
  exact ⟨g, q, hgp, hqp, hpair⟩

/-- The full target implies binary Goldbach, including the boundary value 4. -/
theorem target_implies_binary_goldbach (h : Target) :
    ∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q := by
  intro m hm heven
  obtain ⟨n, hn⟩ := heven
  by_cases hn2 : 2 < n
  · obtain ⟨p, q, hp, hq, hpq⟩ := target_implies_prime_pairs h n hn2
    exact ⟨p, q, hp, hq, by omega⟩
  · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, by omega⟩

end OMA.S_oeis_a005843

#print axioms OMA.S_oeis_a005843.target_implies_prime_pairs

#print axioms OMA.S_oeis_a005843.target_implies_binary_goldbach
