import Mark62_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_0 : Reach 357659 1779748 49536 (scaled 357659 1779748 (atIndex mm62_0 43)) := by
  apply spin_append (y:=atIndex mm62_0 0) (i:=43) (B:=1152) reach_start
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach62_0
