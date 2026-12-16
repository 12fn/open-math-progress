import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table222997 : List ℕ := eval% points 222997 613153 2048 99 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness222997 : Success 222997 := by
  apply wide_end 222997 613153 2048 table222997 99
  · iterate 99 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW31 : List ℕ := [222997]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW31 : ∀ k ∈ extraW31, Success k := by
  unfold extraW31
  exact
    extend witness222997 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW31
