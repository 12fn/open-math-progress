import Mark61_2
import Block61_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_2 : Reach 469949 1649228 149760 (scaled 469949 1649228 (atIndex mm61_2 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_1
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach61_2
