import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table43541 : List ℕ := eval% points 43541 507098 3072 55 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness43541 : Success 43541 := by
  apply wide_end 43541 507098 3072 table43541 55
  · iterate 55 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW25 : List ℕ := [43541]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW25 : ∀ k ∈ extraW25, Success k := by
  unfold extraW25
  exact
    extend witness43541 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW25
