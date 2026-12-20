import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b21000 : block moves table 48000 p q 21000 250 := by decide +kernel
theorem b21250 : block moves table 48000 p q 21250 250 := by decide +kernel
theorem b21500 : block moves table 48000 p q 21500 250 := by decide +kernel
theorem b21750 : block moves table 48000 p q 21750 250 := by decide +kernel
theorem b22000 : block moves table 48000 p q 22000 250 := by decide +kernel
theorem b22250 : block moves table 48000 p q 22250 250 := by decide +kernel
theorem s14 : Seg 21000 22500 :=
  (joinSeg (joinSeg (singleSeg b21000) (joinSeg (singleSeg b21250) (singleSeg b21500))) (joinSeg (singleSeg b21750) (joinSeg (singleSeg b22000) (singleSeg b22250))))

end Dice.Big
