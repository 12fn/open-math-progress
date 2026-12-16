import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table460139 : List ℕ := eval% points 460139 779536 2048 126 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness460139 : Success 460139 := by
  apply wide_end 460139 779536 2048 table460139 126
  · iterate 126 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW42 : List ℕ := [460139]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW42 : ∀ k ∈ extraW42, Success k := by
  unfold extraW42
  exact
    extend witness460139 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW42
