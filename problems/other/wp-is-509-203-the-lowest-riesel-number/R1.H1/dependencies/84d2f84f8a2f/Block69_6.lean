import Mark69_6
import Block69_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_6 : Reach 275293 2335007 344960 (scaled 275293 2335007 (atIndex mm69_6 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_5
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach69_6
