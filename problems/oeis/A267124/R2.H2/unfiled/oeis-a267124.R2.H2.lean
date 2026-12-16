import OMAReductions.R_oeis_a267124_R2

-- Step oeis-a267124.R2.H2: hypothesis H2 of reduction oeis-a267124.R2

-- H2 := ∀ n : ℕ, Odd n → 5 ≤ n → ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧     (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧     (∀ q : ℕ, q.Prime → q ∣ r →       q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧     p + 2 ^ a * r = n

theorem OMA.solution : OMA.R_oeis_a267124_R2.H2 := by
  sorry

