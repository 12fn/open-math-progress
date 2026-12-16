import OMAReductions.R_oeis_a259899_R1

-- Step oeis-a259899.R1.H3: hypothesis H3 of reduction oeis-a259899.R1

-- H3 := let F (n h : ℕ) : ℝ :=     2 / ((h:ℝ)+2) * ∑ j ∈ Finset.range (h+1),       let θ := Real.pi * ((j:ℝ)+1) / ((h:ℝ)+2)       (Real.sin θ)^2 * (2 * Real.cos θ)^(2*n)   ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧     ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧       (m : ℤ) = ⌊Real.sqrt (K^2*n+q) - 1⌋ ∧       (∀ k : ℕ, k+2 = m → 2 * F n (k+1) < F n k + F n (k+2)) ∧       (∀ k : ℕ, k+1 = m → m < n → F n k + F n (k+2) ≤ 2 * F n (k+1))

theorem OMA.solution : OMA.R_oeis_a259899_R1.H3 := by
  sorry

