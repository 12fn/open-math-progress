import Mark61_8
import Block61_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach61_8 : Reach 469949 1649228 440320 (scaled 469949 1649228 (atIndex mm61_8 32)) := by
  apply spin_append (i:=32) (B:=1280) reach61_7
  · iterate 32 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach61_8
