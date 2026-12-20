import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b9000 : block moves table 48000 p q 9000 250 := by decide +kernel
theorem b9250 : block moves table 48000 p q 9250 250 := by decide +kernel
theorem b9500 : block moves table 48000 p q 9500 250 := by decide +kernel
theorem b9750 : block moves table 48000 p q 9750 250 := by decide +kernel
theorem b10000 : block moves table 48000 p q 10000 250 := by decide +kernel
theorem b10250 : block moves table 48000 p q 10250 250 := by decide +kernel
theorem s6 : Seg 9000 10500 :=
  (joinSeg (joinSeg (singleSeg b9000) (joinSeg (singleSeg b9250) (singleSeg b9500))) (joinSeg (singleSeg b9750) (joinSeg (singleSeg b10000) (singleSeg b10250))))

end Dice.Big
