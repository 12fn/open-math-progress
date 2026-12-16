import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table246299 : List ℕ := eval% points 246299 752600 2048 122 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness246299 : Success 246299 := by
  apply wide_end 246299 752600 2048 table246299 122
  · iterate 122 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW41 : List ℕ := [246299]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW41 : ∀ k ∈ extraW41, Success k := by
  unfold extraW41
  exact
    extend witness246299 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW41
