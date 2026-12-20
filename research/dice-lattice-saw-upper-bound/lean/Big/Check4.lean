import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b6000 : block moves table 48000 p q 6000 250 := by decide +kernel
theorem b6250 : block moves table 48000 p q 6250 250 := by decide +kernel
theorem b6500 : block moves table 48000 p q 6500 250 := by decide +kernel
theorem b6750 : block moves table 48000 p q 6750 250 := by decide +kernel
theorem b7000 : block moves table 48000 p q 7000 250 := by decide +kernel
theorem b7250 : block moves table 48000 p q 7250 250 := by decide +kernel
theorem s4 : Seg 6000 7500 :=
  (joinSeg (joinSeg (singleSeg b6000) (joinSeg (singleSeg b6250) (singleSeg b6500))) (joinSeg (singleSeg b6750) (joinSeg (singleSeg b7000) (singleSeg b7250))))

end Dice.Big
