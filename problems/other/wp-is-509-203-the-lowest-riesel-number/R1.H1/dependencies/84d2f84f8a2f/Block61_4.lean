import Mark61_4
import Block61_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_4 : Reach 469949 1649228 249600 (scaled 469949 1649228 (atIndex mm61_4 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_3
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach61_4
