import Mark63_9
import Block63_8
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_9 : Reach 417643 1800787 480384 (scaled 417643 1800787 (atIndex mm63_9 30)) := by
  apply spin_append (i:=30) (B:=1152) reach63_8
  · iterate 30 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach63_9
