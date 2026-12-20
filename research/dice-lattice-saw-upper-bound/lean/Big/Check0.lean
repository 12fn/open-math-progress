import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b0 : block moves table 48000 p q 0 250 := by decide +kernel
theorem b250 : block moves table 48000 p q 250 250 := by decide +kernel
theorem b500 : block moves table 48000 p q 500 250 := by decide +kernel
theorem b750 : block moves table 48000 p q 750 250 := by decide +kernel
theorem b1000 : block moves table 48000 p q 1000 250 := by decide +kernel
theorem b1250 : block moves table 48000 p q 1250 250 := by decide +kernel
theorem s0 : Seg 0 1500 :=
  (joinSeg (joinSeg (singleSeg b0) (joinSeg (singleSeg b250) (singleSeg b500))) (joinSeg (singleSeg b750) (joinSeg (singleSeg b1000) (singleSeg b1250))))

end Dice.Big
