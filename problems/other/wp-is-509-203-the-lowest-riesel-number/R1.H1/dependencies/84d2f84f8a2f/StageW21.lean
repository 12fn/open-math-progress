import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table201193 : List ℕ := eval% points 201193 457615 3072 49 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness201193 : Success 201193 := by
  apply wide_end 201193 457615 3072 table201193 49
  · iterate 49 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW21 : List ℕ := [201193]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW21 : ∀ k ∈ extraW21, Success k := by
  unfold extraW21
  exact
    extend witness201193 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW21
