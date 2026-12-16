import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table144643 : List ℕ := eval% points 144643 498079 3072 54 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness144643 : Success 144643 := by
  apply wide_end 144643 498079 3072 table144643 54
  · iterate 54 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW24 : List ℕ := [144643]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW24 : ∀ k ∈ extraW24, Success k := by
  unfold extraW24
  exact
    extend witness144643 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW24
