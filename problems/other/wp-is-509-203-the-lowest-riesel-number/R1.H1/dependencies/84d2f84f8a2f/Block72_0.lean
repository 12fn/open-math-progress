import Mark72_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_0 : Reach 113983 3201175 49920 (scaled 113983 3201175 (atIndex mm72_0 78)) := by
  apply spin_append (y:=atIndex mm72_0 0) (i:=78) (B:=640) reach_start
  · iterate 78 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · rfl
end RieselBatch
#print axioms RieselBatch.reach72_0
