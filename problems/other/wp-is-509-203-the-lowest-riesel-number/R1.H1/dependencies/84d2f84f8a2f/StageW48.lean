import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table150847 : List ℕ := eval% points 150847 1076441 2048 175 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness150847 : Success 150847 := by
  apply wide_end 150847 1076441 2048 table150847 175
  · iterate 175 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW48 : List ℕ := [150847]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW48 : ∀ k ∈ extraW48, Success k := by
  unfold extraW48
  exact
    extend witness150847 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW48
