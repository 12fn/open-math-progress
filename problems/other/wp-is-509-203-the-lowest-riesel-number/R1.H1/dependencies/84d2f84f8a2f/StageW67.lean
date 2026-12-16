import Block67_11
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness114487 : Success 114487 := by
  apply quarter_end 114487 2198389 61 _ _ reach67_11
  decide +kernel

def extraW67 : List ℕ := [114487]
theorem doneW67 : ∀ k ∈ extraW67, Success k := extend witness114487 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW67
