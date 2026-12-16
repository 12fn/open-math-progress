import Mark72_2
import Block72_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_2 : Reach 113983 3201175 149760 (scaled 113983 3201175 (atIndex mm72_2 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_1
  · iterate 78 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_2
