import WideCert
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def table93997 : List ℕ := eval% points 93997 864401 2048 140 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem witness93997 : Success 93997 := by
  apply wide_end 93997 864401 2048 table93997 140
  · iterate 140 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel

def extraW44 : List ℕ := [93997]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem doneW44 : ∀ k ∈ extraW44, Success k := by
  unfold extraW44
  exact
    extend witness93997 <|
    (by simp)

end RieselBatch
#print axioms RieselBatch.doneW44
