import certificate

namespace OMA.DecimalRace
open S_oeis_a245626
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem counts_4 : race 1 3 4 = 1 ∧ race 3 1 4 = 1 := by
  obtain ⟨h₁,h₃⟩ := computed_race 4 2 4 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_5 : race 1 3 5 = 3 ∧ race 3 1 5 = 2 := by
  obtain ⟨h₁,h₃⟩ := computed_race 5 2 5 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_6 : race 1 3 6 = 5 ∧ race 3 1 6 = 5 := by
  obtain ⟨h₁,h₃⟩ := computed_race 6 2 6 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_7 : race 1 3 7 = 11 ∧ race 3 1 7 = 7 := by
  obtain ⟨h₁,h₃⟩ := computed_race 7 3 7 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_8 : race 1 3 8 = 24 ∧ race 3 1 8 = 10 := by
  obtain ⟨h₁,h₃⟩ := computed_race 8 3 8 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_9 : race 1 3 9 = 32 ∧ race 3 1 9 = 32 := by
  obtain ⟨h₁,h₃⟩ := computed_race 9 3 9 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_10 : race 1 3 10 = 57 ∧ race 3 1 10 = 51 := by
  obtain ⟨h₁,h₃⟩ := computed_race 10 4 10 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_11 : race 1 3 11 = 155 ∧ race 3 1 11 = 59 := by
  obtain ⟨h₁,h₃⟩ := computed_race 11 4 11 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_12 : race 1 3 12 = 198 ∧ race 3 1 12 = 185 := by
  obtain ⟨h₁,h₃⟩ := computed_race 12 4 12 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_13 : race 1 3 13 = 347 ∧ race 3 1 13 = 327 := by
  obtain ⟨h₁,h₃⟩ := computed_race 13 4 13 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_14 : race 1 3 14 = 853 ∧ race 3 1 14 = 443 := by
  obtain ⟨h₁,h₃⟩ := computed_race 14 5 14 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_15 : race 1 3 15 = 1466 ∧ race 3 1 15 = 929 := by
  obtain ⟨h₁,h₃⟩ := computed_race 15 5 15 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_16 : race 1 3 16 = 2243 ∧ race 3 1 16 = 2161 := by
  obtain ⟨h₁,h₃⟩ := computed_race 16 5 16 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_17 : race 1 3 17 = 5159 ∧ race 3 1 17 = 3234 := by
  obtain ⟨h₁,h₃⟩ := computed_race 17 6 17 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_18 : race 1 3 18 = 10543 ∧ race 3 1 18 = 5443 := by
  obtain ⟨h₁,h₃⟩ := computed_race 18 6 18 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_19 : race 1 3 19 = 15507 ∧ race 3 1 19 = 14570 := by
  obtain ⟨h₁,h₃⟩ := computed_race 19 6 19 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_20 : race 1 3 20 = 29073 ∧ race 3 1 20 = 26527 := by
  obtain ⟨h₁,h₃⟩ := computed_race 20 7 20 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_21 : race 1 3 21 = 75762 ∧ race 3 1 21 = 35552 := by
  obtain ⟨h₁,h₃⟩ := computed_race 21 7 21 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem counts_22 : race 1 3 22 = 109453 ∧ race 3 1 22 = 102812 := by
  obtain ⟨h₁,h₃⟩ := computed_race 22 7 22 (by decide) (by decide) (by decide)
  rw [← h₁, ← h₃]
  decide +kernel

theorem initial_range (n : ℕ) (hl : 4 ≤ n) (hu : n ≤ 22) :
    (a n = 0 ∨ a n = 1) ∧ race 3 1 n ≤ race 1 3 n := by
  apply (conclusion_iff n).2
  interval_cases n
  · have := counts_4; omega
  · have := counts_5; omega
  · have := counts_6; omega
  · have := counts_7; omega
  · have := counts_8; omega
  · have := counts_9; omega
  · have := counts_10; omega
  · have := counts_11; omega
  · have := counts_12; omega
  · have := counts_13; omega
  · have := counts_14; omega
  · have := counts_15; omega
  · have := counts_16; omega
  · have := counts_17; omega
  · have := counts_18; omega
  · have := counts_19; omega
  · have := counts_20; omega
  · have := counts_21; omega
  · have := counts_22; omega

#print axioms initial_range
end OMA.DecimalRace
