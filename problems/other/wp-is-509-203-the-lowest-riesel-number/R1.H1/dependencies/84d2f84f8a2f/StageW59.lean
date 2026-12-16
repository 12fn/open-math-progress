import Block59_18
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness234847 : Success 234847 := by
  apply final_end 234847 1535589 61 _ _ reach59_18
  decide +kernel

def extraW59 : List ℕ := [234847]
theorem doneW59 : ∀ k ∈ extraW59, Success k := extend witness234847 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW59
