import Block56_7
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness192089 : Success 192089 := by
  apply final_end 192089 1395688 72 _ _ reach56_7
  decide +kernel

def extraW56 : List ℕ := [192089]
theorem doneW56 : ∀ k ∈ extraW56, Success k := extend witness192089 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW56
