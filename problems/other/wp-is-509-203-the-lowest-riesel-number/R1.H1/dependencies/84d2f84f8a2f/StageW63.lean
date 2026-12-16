import Block63_9
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness417643 : Success 417643 := by
  apply final_end 417643 1800787 94 _ _ reach63_9
  decide +kernel

def extraW63 : List ℕ := [417643]
theorem doneW63 : ∀ k ∈ extraW63, Success k := extend witness417643 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW63
