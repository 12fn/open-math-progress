import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b1500 : block moves table 48000 p q 1500 250 := by decide +kernel
theorem b1750 : block moves table 48000 p q 1750 250 := by decide +kernel
theorem b2000 : block moves table 48000 p q 2000 250 := by decide +kernel
theorem b2250 : block moves table 48000 p q 2250 250 := by decide +kernel
theorem b2500 : block moves table 48000 p q 2500 250 := by decide +kernel
theorem b2750 : block moves table 48000 p q 2750 250 := by decide +kernel
theorem s1 : Seg 1500 3000 :=
  (joinSeg (joinSeg (singleSeg b1500) (joinSeg (singleSeg b1750) (singleSeg b2000))) (joinSeg (singleSeg b2250) (joinSeg (singleSeg b2500) (singleSeg b2750))))

end Dice.Big
