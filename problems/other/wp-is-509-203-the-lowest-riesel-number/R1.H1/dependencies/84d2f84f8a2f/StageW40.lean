import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table212893 : List ℕ := eval% points 212893 730387 2048 118 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness212893 : Success 212893 := by
  apply wide_end 212893 730387 2048 table212893 118
  · iterate 118 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW40 : List ℕ := [212893]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW40 : ∀ k ∈ extraW40, Success k := by
  unfold extraW40
  exact
    extend witness212893 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW40
