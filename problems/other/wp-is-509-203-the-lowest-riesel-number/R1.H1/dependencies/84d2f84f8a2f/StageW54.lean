import Begin54
import Resume
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table71009 : List ℕ := eval% markers 71009 1185112 1536 225 (atIndex begin71009 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness71009 : Success 71009 := by
  apply resume_end 71009 1185112 1536 begin71009 table71009 32 225 began71009
  · iterate 225 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW54 : List ℕ := [71009]
theorem doneW54 : ∀ k ∈ extraW54, Success k := extend witness71009 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW54
