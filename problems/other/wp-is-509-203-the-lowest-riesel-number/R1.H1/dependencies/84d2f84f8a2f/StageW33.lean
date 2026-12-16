import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table279703 : List ℕ := eval% points 279703 616235 2048 100 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness279703 : Success 279703 := by
  apply wide_end 279703 616235 2048 table279703 100
  · iterate 100 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW33 : List ℕ := [279703]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW33 : ∀ k ∈ extraW33, Success k := by
  unfold extraW33
  exact
    extend witness279703 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW33
