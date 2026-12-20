import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b33000 : block moves table 48000 p q 33000 250 := by decide +kernel
theorem b33250 : block moves table 48000 p q 33250 250 := by decide +kernel
theorem b33500 : block moves table 48000 p q 33500 250 := by decide +kernel
theorem b33750 : block moves table 48000 p q 33750 250 := by decide +kernel
theorem b34000 : block moves table 48000 p q 34000 250 := by decide +kernel
theorem b34250 : block moves table 48000 p q 34250 250 := by decide +kernel
theorem s22 : Seg 33000 34500 :=
  (joinSeg (joinSeg (singleSeg b33000) (joinSeg (singleSeg b33250) (singleSeg b33500))) (joinSeg (singleSeg b33750) (joinSeg (singleSeg b34000) (singleSeg b34250))))

end Dice.Big
