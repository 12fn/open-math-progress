import Mark59_14
import Block59_13
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_14 : Reach 234847 1535589 354560 (scaled 234847 1535589 (atIndex mm59_14 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_13
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach59_14
