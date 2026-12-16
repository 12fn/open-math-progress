import Mark61_3
import Block61_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_3 : Reach 469949 1649228 199680 (scaled 469949 1649228 (atIndex mm61_3 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_2
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach61_3
