import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b39000 : block moves table 48000 p q 39000 250 := by decide +kernel
theorem b39250 : block moves table 48000 p q 39250 250 := by decide +kernel
theorem b39500 : block moves table 48000 p q 39500 250 := by decide +kernel
theorem b39750 : block moves table 48000 p q 39750 250 := by decide +kernel
theorem b40000 : block moves table 48000 p q 40000 250 := by decide +kernel
theorem b40250 : block moves table 48000 p q 40250 250 := by decide +kernel
theorem s26 : Seg 39000 40500 :=
  (joinSeg (joinSeg (singleSeg b39000) (joinSeg (singleSeg b39250) (singleSeg b39500))) (joinSeg (singleSeg b39750) (joinSeg (singleSeg b40000) (singleSeg b40250))))

end Dice.Big
