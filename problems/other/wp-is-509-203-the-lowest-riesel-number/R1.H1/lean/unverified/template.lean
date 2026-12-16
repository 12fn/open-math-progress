import OMAReductions.R_wp_is_509_203_the_lowest_riesel_number_R1

-- Step wp-is-509-203-the-lowest-riesel-number.R1.H1: hypothesis H1 of reduction wp-is-509-203-the-lowest-riesel-number.R1

-- H1 := ∀ k : ℕ, Odd k → k < 509203 → k ∉ ({23669, 31859, 38473, 46663, 67117, 74699, 81041, 121889, 129007, 143047, 161669, 206231, 215443, 226153, 234343, 245561, 250027, 315929, 319511, 324011, 325123, 327671, 336839, 342847, 344759, 362609, 363343, 364903, 365159, 368411, 371893, 384539, 386801, 397027, 409753, 444637, 470173, 474491, 477583, 485557, 494743} : Finset ℕ) → ∃ n : ℕ, 1 ≤ n ∧ (k * 2 ^ n - 1).Prime

theorem OMA.solution : OMA.R_wp_is_509_203_the_lowest_riesel_number_R1.H1 := by
  sorry

