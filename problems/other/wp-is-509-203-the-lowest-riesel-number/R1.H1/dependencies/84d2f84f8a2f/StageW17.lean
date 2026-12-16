import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table46271 : List ℕ := eval% points 46271 428210 3072 46 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness46271 : Success 46271 := by
  apply wide_end 46271 428210 3072 table46271 46
  · iterate 46 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW17 : List ℕ := [46271]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW17 : ∀ k ∈ extraW17, Success k := by
  unfold extraW17
  exact
    extend witness46271 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW17
