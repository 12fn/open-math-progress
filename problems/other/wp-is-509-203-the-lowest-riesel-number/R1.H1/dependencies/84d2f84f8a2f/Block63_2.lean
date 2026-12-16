import Mark63_2
import Block63_1
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_2 : Reach 417643 1800787 148608 (scaled 417643 1800787 (atIndex mm63_2 43)) := by
  apply spin_append (i:=43) (B:=1152) reach63_1
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach63_2
