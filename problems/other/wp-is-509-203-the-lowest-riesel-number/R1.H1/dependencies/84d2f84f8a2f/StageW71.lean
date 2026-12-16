import Block71_13
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness342673 : Success 342673 := by
  apply quarter_end 342673 2639439 69 _ _ reach71_13
  decide +kernel

def extraW71 : List ℕ := [342673]
theorem doneW71 : ∀ k ∈ extraW71, Success k := extend witness342673 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW71
