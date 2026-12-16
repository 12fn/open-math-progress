import Block66_11
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness196597 : Success 196597 := by
  apply quarter_end 196597 2178109 73 _ _ reach66_11
  decide +kernel

def extraW66 : List ℕ := [196597]
theorem doneW66 : ∀ k ∈ extraW66, Success k := extend witness196597 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW66
