import Mark63_7
import Block63_6
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_7 : Reach 417643 1800787 396288 (scaled 417643 1800787 (atIndex mm63_7 43)) := by
  apply spin_append (i:=43) (B:=1152) reach63_6
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach63_7
