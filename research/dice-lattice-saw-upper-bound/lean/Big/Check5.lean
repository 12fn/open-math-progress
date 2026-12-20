import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b7500 : block moves table 48000 p q 7500 250 := by decide +kernel
theorem b7750 : block moves table 48000 p q 7750 250 := by decide +kernel
theorem b8000 : block moves table 48000 p q 8000 250 := by decide +kernel
theorem b8250 : block moves table 48000 p q 8250 250 := by decide +kernel
theorem b8500 : block moves table 48000 p q 8500 250 := by decide +kernel
theorem b8750 : block moves table 48000 p q 8750 250 := by decide +kernel
theorem s5 : Seg 7500 9000 :=
  (joinSeg (joinSeg (singleSeg b7500) (joinSeg (singleSeg b7750) (singleSeg b8000))) (joinSeg (singleSeg b8250) (joinSeg (singleSeg b8500) (singleSeg b8750))))

end Dice.Big
