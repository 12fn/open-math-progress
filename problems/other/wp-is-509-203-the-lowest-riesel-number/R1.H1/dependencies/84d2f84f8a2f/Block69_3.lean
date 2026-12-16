import Mark69_3
import Block69_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_3 : Reach 275293 2335007 197120 (scaled 275293 2335007 (atIndex mm69_3 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_2
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach69_3
