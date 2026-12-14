
theorem of_square_mass
    (hs : ∀ n : ℕ, 81920 < n → TailObstruction n →
      (∀ q : ℕ, q^2 ∣ 2^n-n → q^16 ≤ 2^(n-8)) ∧
      (distantMass n^4 < 2^n ∨
        (n ∉ allExceptional (bits n) ∧ distantMass n^4 < 2^(3*n)))) :
    ∀ n : ℕ, 0 < n → (¬∃ p, Prim n p) → n ∈ ({1,5,16} : Finset ℕ) := by
  intro n hn h
  rcases le_or_gt n 81920 with hle|hgt
  · exact prefix_81920 hn hle h
  · exact (h (tail_by_square_mass relations_test hs hgt)).elim
