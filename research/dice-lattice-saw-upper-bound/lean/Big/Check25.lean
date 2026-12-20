import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b37500 : block moves table 48000 p q 37500 250 := by decide +kernel
theorem b37750 : block moves table 48000 p q 37750 250 := by decide +kernel
theorem b38000 : block moves table 48000 p q 38000 250 := by decide +kernel
theorem b38250 : block moves table 48000 p q 38250 250 := by decide +kernel
theorem b38500 : block moves table 48000 p q 38500 250 := by decide +kernel
theorem b38750 : block moves table 48000 p q 38750 250 := by decide +kernel
theorem s25 : Seg 37500 39000 :=
  (joinSeg (joinSeg (singleSeg b37500) (joinSeg (singleSeg b37750) (singleSeg b38000))) (joinSeg (singleSeg b38250) (joinSeg (singleSeg b38500) (singleSeg b38750))))

end Dice.Big
