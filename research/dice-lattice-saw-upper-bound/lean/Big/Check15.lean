import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b22500 : block moves table 48000 p q 22500 250 := by decide +kernel
theorem b22750 : block moves table 48000 p q 22750 250 := by decide +kernel
theorem b23000 : block moves table 48000 p q 23000 250 := by decide +kernel
theorem b23250 : block moves table 48000 p q 23250 250 := by decide +kernel
theorem b23500 : block moves table 48000 p q 23500 250 := by decide +kernel
theorem b23750 : block moves table 48000 p q 23750 250 := by decide +kernel
theorem s15 : Seg 22500 24000 :=
  (joinSeg (joinSeg (singleSeg b22500) (joinSeg (singleSeg b22750) (singleSeg b23000))) (joinSeg (singleSeg b23250) (joinSeg (singleSeg b23500) (singleSeg b23750))))

end Dice.Big
