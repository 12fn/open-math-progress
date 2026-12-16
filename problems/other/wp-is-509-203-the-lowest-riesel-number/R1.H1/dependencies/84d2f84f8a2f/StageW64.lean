import Block64_9
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness345067 : Success 345067 := by
  apply quarter_end 345067 1876573 88 _ _ reach64_9
  decide +kernel

def extraW64 : List ℕ := [345067]
theorem doneW64 : ∀ k ∈ extraW64, Success k := extend witness345067 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW64
