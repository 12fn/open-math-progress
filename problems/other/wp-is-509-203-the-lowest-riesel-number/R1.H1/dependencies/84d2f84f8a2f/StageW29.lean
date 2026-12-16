import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table89707 : List ℕ := eval% points 89707 578313 3072 62 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness89707 : Success 89707 := by
  apply wide_end 89707 578313 3072 table89707 62
  · iterate 62 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW29 : List ℕ := [89707]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW29 : ∀ k ∈ extraW29, Success k := by
  unfold extraW29
  exact
    extend witness89707 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW29
