import Block68_11
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness450457 : Success 450457 := by
  apply quarter_end 450457 2307905 121 _ _ reach68_11
  decide +kernel

def extraW68 : List ℕ := [450457]
theorem doneW68 : ∀ k ∈ extraW68, Success k := extend witness450457 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW68
