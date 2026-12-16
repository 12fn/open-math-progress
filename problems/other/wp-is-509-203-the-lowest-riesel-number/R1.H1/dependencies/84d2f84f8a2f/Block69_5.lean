import Mark69_5
import Block69_4
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach69_5 : Reach 275293 2335007 295680 (scaled 275293 2335007 (atIndex mm69_5 55)) := by
  apply spin_append (i:=55) (B:=896) reach69_4
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach69_5
