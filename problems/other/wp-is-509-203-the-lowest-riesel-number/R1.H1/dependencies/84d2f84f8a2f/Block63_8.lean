import Mark63_8
import Block63_7
namespace RieselBatch
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem reach63_8 : Reach 417643 1800787 445824 (scaled 417643 1800787 (atIndex mm63_8 43)) := by
  apply spin_append (i:=43) (B:=1152) reach63_7
  · iterate 43 apply spin_step
    exact spin_first
    all_goals decide +kernel
  · decide +kernel
end RieselBatch
#print axioms RieselBatch.reach63_8
