import Mark67_5
import Block67_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach67_5 : Reach 114487 2198389 295680 (scaled 114487 2198389 (atIndex mm67_5 55)) := by
  apply spin_append (i:=55) (B:=896) reach67_4
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach67_5
