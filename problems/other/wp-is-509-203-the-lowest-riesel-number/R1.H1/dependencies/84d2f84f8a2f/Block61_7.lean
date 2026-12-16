import Mark61_7
import Block61_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_7 : Reach 469949 1649228 399360 (scaled 469949 1649228 (atIndex mm61_7 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_6
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach61_7
