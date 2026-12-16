import Mark59_3
import Block59_2
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_3 : Reach 234847 1535589 199680 (scaled 234847 1535589 (atIndex mm59_3 39)) := by
  apply spin_append (i:=39) (B:=1280) reach59_2
  · iterate 39 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach59_3
