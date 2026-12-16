import Block69_11
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness275293 : Success 275293 := by
  apply quarter_end 275293 2335007 103 _ _ reach69_11
  decide +kernel

def extraW69 : List ℕ := [275293]
theorem doneW69 : ∀ k ∈ extraW69, Success k := extend witness275293 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW69
