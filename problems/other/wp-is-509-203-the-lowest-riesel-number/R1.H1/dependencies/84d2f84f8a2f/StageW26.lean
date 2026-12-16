import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table401143 : List ℕ := eval% points 401143 532927 3072 57 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness401143 : Success 401143 := by
  apply wide_end 401143 532927 3072 table401143 57
  · iterate 57 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW26 : List ℕ := [401143]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW26 : ∀ k ∈ extraW26, Success k := by
  unfold extraW26
  exact
    extend witness401143 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW26
