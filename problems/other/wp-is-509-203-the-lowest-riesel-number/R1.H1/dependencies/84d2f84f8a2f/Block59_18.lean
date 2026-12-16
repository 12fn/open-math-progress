import Mark59_18
import Block59_17
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach59_18 : Reach 234847 1535589 409600 (scaled 234847 1535589 (atIndex mm59_18 10)) := by
  apply spin_append (i:=10) (B:=1280) reach59_17
  · iterate 10 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach59_18
