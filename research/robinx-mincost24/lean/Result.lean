import Prices
import Fixtures
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000

theorem candidate_legal : Legal candidate :=
  sound candidate (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem reference_legal : Legal reference :=
  sound reference (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem candidate_total : total minCost24 candidate = 9837 := by decide +kernel
theorem reference_total : total minCost24 reference = 12494 := by decide +kernel

theorem improved :
    Legal reference ∧ total minCost24 reference = 12494 ∧
    ∃ s : Schedule, Legal s ∧ total minCost24 s = 9837 ∧
      total minCost24 s < total minCost24 reference := by
  refine ⟨reference_legal, reference_total, candidate, candidate_legal, candidate_total, ?_⟩
  rw [candidate_total, reference_total]
  decide +kernel

#print axioms improved
