import Mark72_3
import Block72_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach72_3 : Reach 113983 3201175 199680 (scaled 113983 3201175 (atIndex mm72_3 78)) := by
  apply spin_append (i:=78) (B:=640) reach72_2
  · iterate 78 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach72_3
