import FullSpin
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def sampleLong : List ℕ := eval% spinMarkers 14347 25997 4 1320 19

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem reach_sample : Reach 14347 25997 5280 (scaled 14347 25997 (atIndex sampleLong 1320)) := by
  apply reach_spin (i:=1320) (B:=4)
  iterate 1320 apply spin_step
  exact spin_first
  all_goals decide +kernel
end RieselBatch
#print axioms RieselBatch.reach_sample
