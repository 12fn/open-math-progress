import Mark68_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach68_0 : Reach 450457 2307905 49280 (scaled 450457 2307905 (atIndex mm68_0 55)) := by
  apply spin_append (y:=atIndex mm68_0 0) (i:=55) (B:=896) reach_start
  · iterate 55 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach68_0
