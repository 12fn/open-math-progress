import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table412717 : List ℕ := eval% points 412717 1084409 2048 176 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness412717 : Success 412717 := by
  apply wide_end 412717 1084409 2048 table412717 176
  · iterate 176 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW49 : List ℕ := [412717]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW49 : ∀ k ∈ extraW49, Success k := by
  unfold extraW49
  exact
    extend witness412717 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW49
