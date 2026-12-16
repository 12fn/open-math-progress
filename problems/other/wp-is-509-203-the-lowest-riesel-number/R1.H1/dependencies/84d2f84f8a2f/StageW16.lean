import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table416413 : List ℕ := eval% points 416413 424791 3072 46 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness416413 : Success 416413 := by
  apply wide_end 416413 424791 3072 table416413 46
  · iterate 46 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW16 : List ℕ := [416413]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW16 : ∀ k ∈ extraW16, Success k := by
  unfold extraW16
  exact
    extend witness416413 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW16
