import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table299617 : List ℕ := eval% points 299617 428917 3072 46 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness299617 : Success 299617 := by
  apply wide_end 299617 428917 3072 table299617 46
  · iterate 46 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW18 : List ℕ := [299617]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW18 : ∀ k ∈ extraW18, Success k := by
  unfold extraW18
  exact
    extend witness299617 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW18
