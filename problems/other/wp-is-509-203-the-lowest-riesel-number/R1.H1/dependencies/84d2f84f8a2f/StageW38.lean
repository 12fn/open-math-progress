import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table204223 : List ℕ := eval% points 204223 696891 2048 113 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness204223 : Success 204223 := by
  apply wide_end 204223 696891 2048 table204223 113
  · iterate 113 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW38 : List ℕ := [204223]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW38 : ∀ k ∈ extraW38, Success k := by
  unfold extraW38
  exact
    extend witness204223 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW38
