import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table261221 : List ℕ := eval% points 261221 689422 2048 112 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness261221 : Success 261221 := by
  apply wide_end 261221 689422 2048 table261221 112
  · iterate 112 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW37 : List ℕ := [261221]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW37 : ∀ k ∈ extraW37, Success k := by
  unfold extraW37
  exact
    extend witness261221 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW37
