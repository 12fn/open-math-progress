import Block75_18
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness485767 : Success 485767 := by
  apply tuned_end 485767 3609357 78 _ _ reach75_18
  decide +kernel

def extraW75 : List ℕ := [485767]
theorem doneW75 : ∀ k ∈ extraW75, Success k := extend witness485767 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW75
