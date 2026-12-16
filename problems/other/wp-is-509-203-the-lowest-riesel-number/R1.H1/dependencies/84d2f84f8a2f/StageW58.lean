import Block58_17
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness325627 : Success 325627 := by
  apply final_end 325627 1472117 109 _ _ reach58_17
  decide +kernel

def extraW58 : List ℕ := [325627]
theorem doneW58 : ∀ k ∈ extraW58, Success k := extend witness325627 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW58
