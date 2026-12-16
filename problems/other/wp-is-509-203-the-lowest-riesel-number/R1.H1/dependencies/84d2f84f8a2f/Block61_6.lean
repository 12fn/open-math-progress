import Mark61_6
import Block61_5
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_6 : Reach 469949 1649228 349440 (scaled 469949 1649228 (atIndex mm61_6 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_5
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach61_6
