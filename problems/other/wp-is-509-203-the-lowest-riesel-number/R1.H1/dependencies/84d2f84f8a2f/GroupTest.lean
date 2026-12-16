import FullSpin
import JoinTest
namespace RieselBatch

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def seriesTest_0 : List ℕ := eval% spinMarkers 14347 25997 24 200 startTest

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem reachGroupTest_0 : Reach 14347 25997 4800 (scaled 14347 25997 (atIndex seriesTest_0 200)) := by
  apply reach_spin (i:=200) (B:=24)
  iterate 200 apply spin_step
  exact spin_first
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
def seriesTest_1 : List ℕ := eval% spinMarkers 14347 25997 24 50 (atIndex seriesTest_0 200)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem testRegroup : Reach 14347 25997 6000 (scaled 14347 25997 (atIndex seriesTest_1 50)) := by
  apply spin_append (i:=50) (B:=24) reachGroupTest_0
  · iterate 50 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
namespace RieselBatch
theorem testRegroupZero : Reach 14347 25997 6000 0 := by
  rw [← show scaled 14347 25997 (atIndex seriesTest_1 50) = 0 from by decide +kernel]
  exact testRegroup
end RieselBatch
#print axioms RieselBatch.testRegroupZero
