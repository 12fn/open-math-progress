import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b27000 : block moves table 48000 p q 27000 250 := by decide +kernel
theorem b27250 : block moves table 48000 p q 27250 250 := by decide +kernel
theorem b27500 : block moves table 48000 p q 27500 250 := by decide +kernel
theorem b27750 : block moves table 48000 p q 27750 250 := by decide +kernel
theorem b28000 : block moves table 48000 p q 28000 250 := by decide +kernel
theorem b28250 : block moves table 48000 p q 28250 250 := by decide +kernel
theorem s18 : Seg 27000 28500 :=
  (joinSeg (joinSeg (singleSeg b27000) (joinSeg (singleSeg b27250) (singleSeg b27500))) (joinSeg (singleSeg b27750) (joinSeg (singleSeg b28000) (singleSeg b28250))))

end Dice.Big
