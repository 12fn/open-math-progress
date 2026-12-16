import Begin51
import Resume
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table500621 : List ℕ := eval% markers 500621 1138518 1536 215 (atIndex begin500621 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness500621 : Success 500621 := by
  apply resume_end 500621 1138518 1536 begin500621 table500621 32 215 began500621
  · iterate 215 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW51 : List ℕ := [500621]
theorem doneW51 : ∀ k ∈ extraW51, Success k := extend witness500621 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW51
