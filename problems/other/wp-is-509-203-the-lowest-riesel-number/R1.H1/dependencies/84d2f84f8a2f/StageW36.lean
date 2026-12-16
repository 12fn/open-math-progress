import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table215503 : List ℕ := eval% points 215503 649891 2048 105 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness215503 : Success 215503 := by
  apply wide_end 215503 649891 2048 table215503 105
  · iterate 105 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW36 : List ℕ := [215503]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW36 : ∀ k ∈ extraW36, Success k := by
  unfold extraW36
  exact
    extend witness215503 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW36
