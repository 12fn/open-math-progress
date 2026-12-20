import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b18000 : block moves table 48000 p q 18000 250 := by decide +kernel
theorem b18250 : block moves table 48000 p q 18250 250 := by decide +kernel
theorem b18500 : block moves table 48000 p q 18500 250 := by decide +kernel
theorem b18750 : block moves table 48000 p q 18750 250 := by decide +kernel
theorem b19000 : block moves table 48000 p q 19000 250 := by decide +kernel
theorem b19250 : block moves table 48000 p q 19250 250 := by decide +kernel
theorem s12 : Seg 18000 19500 :=
  (joinSeg (joinSeg (singleSeg b18000) (joinSeg (singleSeg b18250) (singleSeg b18500))) (joinSeg (singleSeg b18750) (joinSeg (singleSeg b19000) (singleSeg b19250))))

end Dice.Big
