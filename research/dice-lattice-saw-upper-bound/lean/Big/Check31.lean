import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b46500 : block moves table 48000 p q 46500 250 := by decide +kernel
theorem b46750 : block moves table 48000 p q 46750 250 := by decide +kernel
theorem b47000 : block moves table 48000 p q 47000 250 := by decide +kernel
theorem b47250 : block moves table 48000 p q 47250 250 := by decide +kernel
theorem b47500 : block moves table 48000 p q 47500 250 := by decide +kernel
theorem b47750 : block moves table 48000 p q 47750 250 := by decide +kernel
theorem s31 : Seg 46500 48000 :=
  (joinSeg (joinSeg (singleSeg b46500) (joinSeg (singleSeg b46750) (singleSeg b47000))) (joinSeg (singleSeg b47250) (joinSeg (singleSeg b47500) (singleSeg b47750))))

end Dice.Big
