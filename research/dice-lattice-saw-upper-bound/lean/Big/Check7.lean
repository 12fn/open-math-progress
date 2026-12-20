import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b10500 : block moves table 48000 p q 10500 250 := by decide +kernel
theorem b10750 : block moves table 48000 p q 10750 250 := by decide +kernel
theorem b11000 : block moves table 48000 p q 11000 250 := by decide +kernel
theorem b11250 : block moves table 48000 p q 11250 250 := by decide +kernel
theorem b11500 : block moves table 48000 p q 11500 250 := by decide +kernel
theorem b11750 : block moves table 48000 p q 11750 250 := by decide +kernel
theorem s7 : Seg 10500 12000 :=
  (joinSeg (joinSeg (singleSeg b10500) (joinSeg (singleSeg b10750) (singleSeg b11000))) (joinSeg (singleSeg b11250) (joinSeg (singleSeg b11500) (singleSeg b11750))))

end Dice.Big
