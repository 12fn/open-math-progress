import Mark62_8
import Block62_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach62_8 : Reach 357659 1779748 445824 (scaled 357659 1779748 (atIndex mm62_8 43)) := by
  apply spin_append (i:=43) (B:=1152) reach62_7
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach62_8
