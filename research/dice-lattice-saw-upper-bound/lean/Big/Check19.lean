import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b28500 : block moves table 48000 p q 28500 250 := by decide +kernel
theorem b28750 : block moves table 48000 p q 28750 250 := by decide +kernel
theorem b29000 : block moves table 48000 p q 29000 250 := by decide +kernel
theorem b29250 : block moves table 48000 p q 29250 250 := by decide +kernel
theorem b29500 : block moves table 48000 p q 29500 250 := by decide +kernel
theorem b29750 : block moves table 48000 p q 29750 250 := by decide +kernel
theorem s19 : Seg 28500 30000 :=
  (joinSeg (joinSeg (singleSeg b28500) (joinSeg (singleSeg b28750) (singleSeg b29000))) (joinSeg (singleSeg b29250) (joinSeg (singleSeg b29500) (singleSeg b29750))))

end Dice.Big
