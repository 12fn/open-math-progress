import Mark69_2
import Block69_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_2 : Reach 275293 2335007 147840 (scaled 275293 2335007 (atIndex mm69_2 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_1
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach69_2
