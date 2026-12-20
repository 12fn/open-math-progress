import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b16500 : block moves table 48000 p q 16500 250 := by decide +kernel
theorem b16750 : block moves table 48000 p q 16750 250 := by decide +kernel
theorem b17000 : block moves table 48000 p q 17000 250 := by decide +kernel
theorem b17250 : block moves table 48000 p q 17250 250 := by decide +kernel
theorem b17500 : block moves table 48000 p q 17500 250 := by decide +kernel
theorem b17750 : block moves table 48000 p q 17750 250 := by decide +kernel
theorem s11 : Seg 16500 18000 :=
  (joinSeg (joinSeg (singleSeg b16500) (joinSeg (singleSeg b16750) (singleSeg b17000))) (joinSeg (singleSeg b17250) (joinSeg (singleSeg b17500) (singleSeg b17750))))

end Dice.Big
