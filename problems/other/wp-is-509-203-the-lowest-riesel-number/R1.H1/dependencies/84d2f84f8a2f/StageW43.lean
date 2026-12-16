import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table659 : List ℕ := eval% points 659 800516 2048 130 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness659 : Success 659 := by
  apply wide_end 659 800516 2048 table659 130
  · iterate 130 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW43 : List ℕ := [659]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW43 : ∀ k ∈ extraW43, Success k := by
  unfold extraW43
  exact
    extend witness659 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW43
