import Begin50
import Resume
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table504613 : List ℕ := eval% markers 504613 1136459 1536 214 (atIndex begin504613 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness504613 : Success 504613 := by
  apply resume_end 504613 1136459 1536 begin504613 table504613 32 214 began504613
  · iterate 214 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW50 : List ℕ := [504613]
theorem doneW50 : ∀ k ∈ extraW50, Success k := extend witness504613 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW50
