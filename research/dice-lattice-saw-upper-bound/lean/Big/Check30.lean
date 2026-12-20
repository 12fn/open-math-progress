import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b45000 : block moves table 48000 p q 45000 250 := by decide +kernel
theorem b45250 : block moves table 48000 p q 45250 250 := by decide +kernel
theorem b45500 : block moves table 48000 p q 45500 250 := by decide +kernel
theorem b45750 : block moves table 48000 p q 45750 250 := by decide +kernel
theorem b46000 : block moves table 48000 p q 46000 250 := by decide +kernel
theorem b46250 : block moves table 48000 p q 46250 250 := by decide +kernel
theorem s30 : Seg 45000 46500 :=
  (joinSeg (joinSeg (singleSeg b45000) (joinSeg (singleSeg b45250) (singleSeg b45500))) (joinSeg (singleSeg b45750) (joinSeg (singleSeg b46000) (singleSeg b46250))))

end Dice.Big
