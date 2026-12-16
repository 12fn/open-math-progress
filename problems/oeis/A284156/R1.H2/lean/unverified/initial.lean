import OMAReductions.R_oeis_a284156_R1

-- Step oeis-a284156.R1.H2: hypothesis H2 of reduction oeis-a284156.R1

-- H2 := ∃ d : ℝ, Tendsto (fun x : ℕ =>     (Set.ncard {m : ℕ | m ≤ x ∧ Even m ∧ IsUntouchable4 m} : ℝ) / (x : ℝ))     atTop (nhds d)

theorem OMA.solution : OMA.R_oeis_a284156_R1.H2 := by
  sorry

