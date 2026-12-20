import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b24000 : block moves table 48000 p q 24000 250 := by decide +kernel
theorem b24250 : block moves table 48000 p q 24250 250 := by decide +kernel
theorem b24500 : block moves table 48000 p q 24500 250 := by decide +kernel
theorem b24750 : block moves table 48000 p q 24750 250 := by decide +kernel
theorem b25000 : block moves table 48000 p q 25000 250 := by decide +kernel
theorem b25250 : block moves table 48000 p q 25250 250 := by decide +kernel
theorem s16 : Seg 24000 25500 :=
  (joinSeg (joinSeg (singleSeg b24000) (joinSeg (singleSeg b24250) (singleSeg b24500))) (joinSeg (singleSeg b24750) (joinSeg (singleSeg b25000) (singleSeg b25250))))

end Dice.Big
