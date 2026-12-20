import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b25500 : block moves table 48000 p q 25500 250 := by decide +kernel
theorem b25750 : block moves table 48000 p q 25750 250 := by decide +kernel
theorem b26000 : block moves table 48000 p q 26000 250 := by decide +kernel
theorem b26250 : block moves table 48000 p q 26250 250 := by decide +kernel
theorem b26500 : block moves table 48000 p q 26500 250 := by decide +kernel
theorem b26750 : block moves table 48000 p q 26750 250 := by decide +kernel
theorem s17 : Seg 25500 27000 :=
  (joinSeg (joinSeg (singleSeg b25500) (joinSeg (singleSeg b25750) (singleSeg b26000))) (joinSeg (singleSeg b26250) (joinSeg (singleSeg b26500) (singleSeg b26750))))

end Dice.Big
