import Begin53
import Resume
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table152713 : List ℕ := eval% markers 152713 1154707 1536 218 (atIndex begin152713 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness152713 : Success 152713 := by
  apply resume_end 152713 1154707 1536 begin152713 table152713 32 218 began152713
  · iterate 218 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW53 : List ℕ := [152713]
theorem doneW53 : ∀ k ∈ extraW53, Success k := extend witness152713 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW53
