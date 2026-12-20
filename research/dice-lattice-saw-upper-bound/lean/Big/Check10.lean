import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b15000 : block moves table 48000 p q 15000 250 := by decide +kernel
theorem b15250 : block moves table 48000 p q 15250 250 := by decide +kernel
theorem b15500 : block moves table 48000 p q 15500 250 := by decide +kernel
theorem b15750 : block moves table 48000 p q 15750 250 := by decide +kernel
theorem b16000 : block moves table 48000 p q 16000 250 := by decide +kernel
theorem b16250 : block moves table 48000 p q 16250 250 := by decide +kernel
theorem s10 : Seg 15000 16500 :=
  (joinSeg (joinSeg (singleSeg b15000) (joinSeg (singleSeg b15250) (singleSeg b15500))) (joinSeg (singleSeg b15750) (joinSeg (singleSeg b16000) (singleSeg b16250))))

end Dice.Big
