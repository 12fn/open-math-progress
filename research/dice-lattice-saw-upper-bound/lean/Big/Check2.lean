import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b3000 : block moves table 48000 p q 3000 250 := by decide +kernel
theorem b3250 : block moves table 48000 p q 3250 250 := by decide +kernel
theorem b3500 : block moves table 48000 p q 3500 250 := by decide +kernel
theorem b3750 : block moves table 48000 p q 3750 250 := by decide +kernel
theorem b4000 : block moves table 48000 p q 4000 250 := by decide +kernel
theorem b4250 : block moves table 48000 p q 4250 250 := by decide +kernel
theorem s2 : Seg 3000 4500 :=
  (joinSeg (joinSeg (singleSeg b3000) (joinSeg (singleSeg b3250) (singleSeg b3500))) (joinSeg (singleSeg b3750) (joinSeg (singleSeg b4000) (singleSeg b4250))))

end Dice.Big
