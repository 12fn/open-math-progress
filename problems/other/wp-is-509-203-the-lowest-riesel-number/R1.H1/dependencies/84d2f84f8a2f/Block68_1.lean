import Mark68_1
import Block68_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_1 : Reach 450457 2307905 98560 (scaled 450457 2307905 (atIndex mm68_1 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_0
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach68_1
