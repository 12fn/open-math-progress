import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b13500 : block moves table 48000 p q 13500 250 := by decide +kernel
theorem b13750 : block moves table 48000 p q 13750 250 := by decide +kernel
theorem b14000 : block moves table 48000 p q 14000 250 := by decide +kernel
theorem b14250 : block moves table 48000 p q 14250 250 := by decide +kernel
theorem b14500 : block moves table 48000 p q 14500 250 := by decide +kernel
theorem b14750 : block moves table 48000 p q 14750 250 := by decide +kernel
theorem s9 : Seg 13500 15000 :=
  (joinSeg (joinSeg (singleSeg b13500) (joinSeg (singleSeg b13750) (singleSeg b14000))) (joinSeg (singleSeg b14250) (joinSeg (singleSeg b14500) (singleSeg b14750))))

end Dice.Big
