import Block72_16
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness113983 : Success 113983 := by
  apply tuned_end 113983 3201175 61 _ _ reach72_16
  decide +kernel

def extraW72 : List ℕ := [113983]
theorem doneW72 : ∀ k ∈ extraW72, Success k := extend witness113983 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW72
