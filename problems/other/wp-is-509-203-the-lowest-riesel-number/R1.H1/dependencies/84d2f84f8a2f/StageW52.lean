import Begin52
import Resume
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table350107 : List ℕ := eval% markers 350107 1144101 1536 216 (atIndex begin350107 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness350107 : Success 350107 := by
  apply resume_end 350107 1144101 1536 begin350107 table350107 32 216 began350107
  · iterate 216 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW52 : List ℕ := [350107]
theorem doneW52 : ∀ k ∈ extraW52, Success k := extend witness350107 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW52
