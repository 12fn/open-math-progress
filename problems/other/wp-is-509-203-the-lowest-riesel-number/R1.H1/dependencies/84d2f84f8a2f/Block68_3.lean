import Mark68_3
import Block68_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_3 : Reach 450457 2307905 197120 (scaled 450457 2307905 (atIndex mm68_3 55)) := by
  apply spin_append (i:=55) (B:=896) reach68_2
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach68_3
