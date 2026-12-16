import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table109897 : List ℕ := eval% points 109897 630221 2048 102 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness109897 : Success 109897 := by
  apply wide_end 109897 630221 2048 table109897 102
  · iterate 102 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW35 : List ℕ := [109897]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW35 : ∀ k ∈ extraW35, Success k := by
  unfold extraW35
  exact
    extend witness109897 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW35
