import Block70_12
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness26773 : Success 26773 := by
  apply quarter_end 26773 2465343 29 _ _ reach70_12
  decide +kernel

def extraW70 : List ℕ := [26773]
theorem doneW70 : ∀ k ∈ extraW70, Success k := extend witness26773 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW70
