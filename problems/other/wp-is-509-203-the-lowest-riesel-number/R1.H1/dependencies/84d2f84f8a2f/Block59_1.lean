import Mark59_1
import Block59_0
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_1 : Reach 234847 1535589 99840 (scaled 234847 1535589 (atIndex mm59_1 39)) := by
  apply spin_append (i:=39) (B:=1280) reach59_0
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach59_1
