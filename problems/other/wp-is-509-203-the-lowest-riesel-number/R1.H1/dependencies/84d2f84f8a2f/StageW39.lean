import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table220033 : List ℕ := eval% points 220033 719731 2048 117 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness220033 : Success 220033 := by
  apply wide_end 220033 719731 2048 table220033 117
  · iterate 117 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW39 : List ℕ := [220033]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW39 : ∀ k ∈ extraW39, Success k := by
  unfold extraW39
  exact
    extend witness220033 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW39
