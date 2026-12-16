import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table309817 : List ℕ := eval% points 309817 901173 2048 146 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness309817 : Success 309817 := by
  apply wide_end 309817 901173 2048 table309817 146
  · iterate 146 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW46 : List ℕ := [309817]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW46 : ∀ k ∈ extraW46, Success k := by
  unfold extraW46
  exact
    extend witness309817 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW46
