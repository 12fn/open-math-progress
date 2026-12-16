import FourthChain
import Shadow
namespace RieselBatch

set_option maxHeartbeats 0 in
def trialSeed : ℕ := eval% chooseSeed 14347 25997 3
set_option maxHeartbeats 0 in
def trialA : List ℕ := eval% markers 14347 25997 128 30 (later 14347 25997 trialSeed)
set_option maxHeartbeats 0 in
theorem pieceA : Reach 14347 25997 3840 (atIndex trialA 30) := by
  apply reach_append (y:=atIndex trialA 0) (i:=30) (B:=128) reach_start
  · iterate 30 apply wide_step
    exact first_point
    all_goals decide +kernel
  · rfl
set_option maxHeartbeats 0 in
def trialB : List ℕ := eval% markers 14347 25997 128 25 (atIndex trialA 30)
set_option maxHeartbeats 0 in
theorem pieceB : Reach 14347 25997 7040 (atIndex trialB 25) := by
  apply reach_append (i:=25) (B:=128) pieceA
  · iterate 25 apply wide_step
    exact first_point
    all_goals decide +kernel
  · decide +kernel
set_option maxHeartbeats 0 in
theorem small_test : Success 14347 := by
  apply reach_end 14347 25997 38 _ _ pieceB
  decide +kernel
end RieselBatch
#print axioms RieselBatch.small_test
