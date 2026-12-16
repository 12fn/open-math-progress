import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table398533 : List ℕ := eval% points 398533 419107 3072 45 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness398533 : Success 398533 := by
  apply wide_end 398533 419107 3072 table398533 45
  · iterate 45 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW15 : List ℕ := [398533]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW15 : ∀ k ∈ extraW15, Success k := by
  unfold extraW15
  exact
    extend witness398533 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW15
