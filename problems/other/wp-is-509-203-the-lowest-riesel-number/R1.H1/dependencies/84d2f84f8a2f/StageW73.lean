import Block73_17
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness191249 : Success 191249 := by
  apply tuned_end 191249 3417696 57 _ _ reach73_17
  decide +kernel

def extraW73 : List ℕ := [191249]
theorem doneW73 : ∀ k ∈ extraW73, Success k := extend witness191249 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW73
