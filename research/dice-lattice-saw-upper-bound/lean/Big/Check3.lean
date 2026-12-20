import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b4500 : block moves table 48000 p q 4500 250 := by decide +kernel
theorem b4750 : block moves table 48000 p q 4750 250 := by decide +kernel
theorem b5000 : block moves table 48000 p q 5000 250 := by decide +kernel
theorem b5250 : block moves table 48000 p q 5250 250 := by decide +kernel
theorem b5500 : block moves table 48000 p q 5500 250 := by decide +kernel
theorem b5750 : block moves table 48000 p q 5750 250 := by decide +kernel
theorem s3 : Seg 4500 6000 :=
  (joinSeg (joinSeg (singleSeg b4500) (joinSeg (singleSeg b4750) (singleSeg b5000))) (joinSeg (singleSeg b5250) (joinSeg (singleSeg b5500) (singleSeg b5750))))

end Dice.Big
