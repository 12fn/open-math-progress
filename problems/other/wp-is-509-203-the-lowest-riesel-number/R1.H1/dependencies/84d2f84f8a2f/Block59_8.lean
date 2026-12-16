import Mark59_8
import Block59_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_8 : Reach 234847 1535589 270080 (scaled 234847 1535589 (atIndex mm59_8 11)) := by
  apply spin_append (i:=11) (B:=1280) reach59_7
  · iterate 11 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach59_8
