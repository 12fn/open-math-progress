import Block65_10
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness467917 : Success 467917 := by
  apply quarter_end 467917 1993429 97 _ _ reach65_10
  decide +kernel

def extraW65 : List ℕ := [467917]
theorem doneW65 : ∀ k ∈ extraW65, Success k := extend witness467917 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW65
