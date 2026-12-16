import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table465869 : List ℕ := eval% points 465869 497596 3072 53 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness465869 : Success 465869 := by
  apply wide_end 465869 497596 3072 table465869 53
  · iterate 53 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW23 : List ℕ := [465869]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW23 : ∀ k ∈ extraW23, Success k := by
  unfold extraW23
  exact
    extend witness465869 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW23
