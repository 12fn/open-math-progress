import Block62_9
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness357659 : Success 357659 := by
  apply final_end 357659 1779748 89 _ _ reach62_9
  decide +kernel

def extraW62 : List ℕ := [357659]
theorem doneW62 : ∀ k ∈ extraW62, Success k := extend witness357659 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW62
