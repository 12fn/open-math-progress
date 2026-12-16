import Mark62_9
import Block62_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_9 : Reach 357659 1779748 475776 (scaled 357659 1779748 (atIndex mm62_9 26)) := by
  apply spin_append (i:=26) (B:=1152) reach62_8
  · iterate 26 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach62_9
