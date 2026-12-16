import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table162941 : List ℕ := eval% points 162941 993718 2048 161 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness162941 : Success 162941 := by
  apply wide_end 162941 993718 2048 table162941 161
  · iterate 161 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW47 : List ℕ := [162941]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW47 : ∀ k ∈ extraW47, Success k := by
  unfold extraW47
  exact
    extend witness162941 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW47
