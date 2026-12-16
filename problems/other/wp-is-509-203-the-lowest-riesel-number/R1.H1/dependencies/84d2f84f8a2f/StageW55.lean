import Begin55
import Resume
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table502541 : List ℕ := eval% markers 502541 1199930 1536 228 (atIndex begin502541 32)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness502541 : Success 502541 := by
  apply resume_end 502541 1199930 1536 begin502541 table502541 32 228 began502541
  · iterate 228 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
  · decide +kernel

def extraW55 : List ℕ := [502541]
theorem doneW55 : ∀ k ∈ extraW55, Success k := extend witness502541 (by simp)
end RieselBatch
#print axioms RieselBatch.doneW55
