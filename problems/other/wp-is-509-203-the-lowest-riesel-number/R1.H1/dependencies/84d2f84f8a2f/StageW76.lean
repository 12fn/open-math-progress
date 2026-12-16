import Block76_18
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness65531 : Success 65531 := by
  apply tuned_end 65531 3629342 63 _ _ reach76_18
  decide +kernel

def extraW76 : List ℕ := [65531]
theorem doneW76 : ∀ k ∈ extraW76, Success k := extend witness65531 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW76
