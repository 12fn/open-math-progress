import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table458743 : List ℕ := eval% points 458743 547791 3072 59 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness458743 : Success 458743 := by
  apply wide_end 458743 547791 3072 table458743 59
  · iterate 59 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW27 : List ℕ := [458743]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW27 : ∀ k ∈ extraW27, Success k := by
  unfold extraW27
  exact
    extend witness458743 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW27
