import Block74_17
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness428639 : Success 428639 := by
  apply tuned_end 428639 3506452 94 _ _ reach74_17
  decide +kernel

def extraW74 : List ℕ := [428639]
theorem doneW74 : ∀ k ∈ extraW74, Success k := extend witness428639 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW74
