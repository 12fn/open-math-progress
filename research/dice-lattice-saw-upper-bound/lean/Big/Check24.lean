import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b36000 : block moves table 48000 p q 36000 250 := by decide +kernel
theorem b36250 : block moves table 48000 p q 36250 250 := by decide +kernel
theorem b36500 : block moves table 48000 p q 36500 250 := by decide +kernel
theorem b36750 : block moves table 48000 p q 36750 250 := by decide +kernel
theorem b37000 : block moves table 48000 p q 37000 250 := by decide +kernel
theorem b37250 : block moves table 48000 p q 37250 250 := by decide +kernel
theorem s24 : Seg 36000 37500 :=
  (joinSeg (joinSeg (singleSeg b36000) (joinSeg (singleSeg b36250) (singleSeg b36500))) (joinSeg (singleSeg b36750) (joinSeg (singleSeg b37000) (singleSeg b37250))))

end Dice.Big
