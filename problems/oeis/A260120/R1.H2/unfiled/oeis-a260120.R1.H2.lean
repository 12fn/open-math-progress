import OMAReductions.R_oeis_a260120_R1

-- Step oeis-a260120.R1.H2: hypothesis H2 of reduction oeis-a260120.R1

-- H2 := ∀ a b c m : ℤ, 0 < a → Int.gcd (Int.gcd a b) (c - m) = 1 → c % 2 = ((a + b + 1) * (m + 1)) % 2 → ¬ IsSquare (b ^ 2 - 4 * a * (c - m)) → ¬ (3 : ℤ) ∣ (Int.gcd (a * m - b) (b ^ 2 + b - a * c - 1) : ℤ) → ∀ n : ℕ, 1 ≤ n → ∃ x ∈ S m n, ∃ y ∈ S m n, a * x ^ 2 + b * x + c = y

theorem OMA.solution : OMA.R_oeis_a260120_R1.H2 := by
  sorry

