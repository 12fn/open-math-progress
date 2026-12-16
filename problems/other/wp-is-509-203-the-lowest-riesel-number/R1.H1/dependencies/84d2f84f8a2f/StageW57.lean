import Block57_7
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness149797 : Success 149797 := by
  apply final_end 149797 1414137 53 _ _ reach57_7
  decide +kernel

def extraW57 : List ℕ := [149797]
theorem doneW57 : ∀ k ∈ extraW57, Success k := extend witness149797 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW57
