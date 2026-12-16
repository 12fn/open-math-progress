import Mark67_4
import Block67_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_4 : Reach 114487 2198389 246400 (scaled 114487 2198389 (atIndex mm67_4 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_3
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach67_4
