import Block60_8
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness110413 : Success 110413 := by
  apply final_end 110413 1591999 60 _ _ reach60_8
  decide +kernel

def extraW60 : List ℕ := [110413]
theorem doneW60 : ∀ k ∈ extraW60, Success k := extend witness110413 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW60
