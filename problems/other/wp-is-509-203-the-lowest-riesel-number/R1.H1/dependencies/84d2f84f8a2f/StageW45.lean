import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table170591 : List ℕ := eval% points 170591 866870 2048 141 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness170591 : Success 170591 := by
  apply wide_end 170591 866870 2048 table170591 141
  · iterate 141 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW45 : List ℕ := [170591]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW45 : ∀ k ∈ extraW45, Success k := by
  unfold extraW45
  exact
    extend witness170591 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW45
