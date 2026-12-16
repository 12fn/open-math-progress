import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table103811 : List ℕ := eval% points 103811 114034 4096 9 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness103811 : Success 103811 := by
  apply wide_end 103811 114034 4096 table103811 9
  · iterate 9 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraLast : List ℕ := [103811]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneLast : ∀ k ∈ extraLast, Success k := by
  unfold extraLast
  exact
    extend witness103811 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneLast
