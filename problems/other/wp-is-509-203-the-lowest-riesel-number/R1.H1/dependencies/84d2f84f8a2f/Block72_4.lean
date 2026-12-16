import Mark72_4
import Block72_3
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_4 : Reach 113983 3201175 249600 (scaled 113983 3201175 (atIndex mm72_4 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_3
  · iterate 78 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_4
