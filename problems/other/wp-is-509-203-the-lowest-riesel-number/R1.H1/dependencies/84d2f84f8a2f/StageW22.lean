import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table401617 : List ℕ := eval% points 401617 470149 3072 51 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness401617 : Success 401617 := by
  apply wide_end 401617 470149 3072 table401617 51
  · iterate 51 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW22 : List ℕ := [401617]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW22 : ∀ k ∈ extraW22, Success k := by
  unfold extraW22
  exact
    extend witness401617 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW22
