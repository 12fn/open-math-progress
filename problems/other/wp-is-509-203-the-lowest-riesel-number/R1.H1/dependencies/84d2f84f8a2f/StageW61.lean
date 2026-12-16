import Block61_8
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness469949 : Success 469949 := by
  apply final_end 469949 1649228 123 _ _ reach61_8
  decide +kernel

def extraW61 : List ℕ := [469949]
theorem doneW61 : ∀ k ∈ extraW61, Success k := extend witness469949 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW61
