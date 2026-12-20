import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b43500 : block moves table 48000 p q 43500 250 := by decide +kernel
theorem b43750 : block moves table 48000 p q 43750 250 := by decide +kernel
theorem b44000 : block moves table 48000 p q 44000 250 := by decide +kernel
theorem b44250 : block moves table 48000 p q 44250 250 := by decide +kernel
theorem b44500 : block moves table 48000 p q 44500 250 := by decide +kernel
theorem b44750 : block moves table 48000 p q 44750 250 := by decide +kernel
theorem s29 : Seg 43500 45000 :=
  (joinSeg (joinSeg (singleSeg b43500) (joinSeg (singleSeg b43750) (singleSeg b44000))) (joinSeg (singleSeg b44250) (joinSeg (singleSeg b44500) (singleSeg b44750))))

end Dice.Big
