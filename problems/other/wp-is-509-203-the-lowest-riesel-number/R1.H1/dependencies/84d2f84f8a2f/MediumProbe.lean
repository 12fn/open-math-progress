import FullSpin
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def sampleSmall : List ℕ := eval% spinMarkers 14347 25997 4 200 19

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem reach_medium : Reach 14347 25997 800 (scaled 14347 25997 (atIndex sampleSmall 200)) := by
  apply reach_spin (i:=200) (B:=4)
  iterate 200 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.reach_medium
