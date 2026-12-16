import Mark74_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach74_0 : Reach 428639 3506452 49664 (scaled 428639 3506452 (atIndex mm74_0 97)) := by
  apply spin_append (y:=atIndex mm74_0 0) (i:=97) (B:=512) reach_start
  · iterate 97 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach74_0
