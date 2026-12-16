import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table126667 : List ℕ := eval% points 126667 626497 2048 101 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness126667 : Success 126667 := by
  apply wide_end 126667 626497 2048 table126667 101
  · iterate 101 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW34 : List ℕ := [126667]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW34 : ∀ k ∈ extraW34, Success k := by
  unfold extraW34
  exact
    extend witness126667 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW34
