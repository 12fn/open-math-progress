import Mark59_16
import Block59_15
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_16 : Reach 234847 1535589 382720 (scaled 234847 1535589 (atIndex mm59_16 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_15
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach59_16
