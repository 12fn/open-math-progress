import Mark61_1
import Block61_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_1 : Reach 469949 1649228 99840 (scaled 469949 1649228 (atIndex mm61_1 39)) := by
  apply spin_append (i:=39) (B:=1280) reach61_0
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach61_1
