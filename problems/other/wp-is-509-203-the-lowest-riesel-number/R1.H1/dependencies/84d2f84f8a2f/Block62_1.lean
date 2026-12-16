import Mark62_1
import Block62_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_1 : Reach 357659 1779748 99072 (scaled 357659 1779748 (atIndex mm62_1 43)) := by
  apply spin_append (i:=43) (B:=1152) reach62_0
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach62_1
