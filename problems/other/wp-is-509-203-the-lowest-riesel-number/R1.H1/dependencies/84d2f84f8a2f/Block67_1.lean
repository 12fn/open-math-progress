import Mark67_1
import Block67_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_1 : Reach 114487 2198389 98560 (scaled 114487 2198389 (atIndex mm67_1 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_0
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach67_1
