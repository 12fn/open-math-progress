import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b34500 : block moves table 48000 p q 34500 250 := by decide +kernel
theorem b34750 : block moves table 48000 p q 34750 250 := by decide +kernel
theorem b35000 : block moves table 48000 p q 35000 250 := by decide +kernel
theorem b35250 : block moves table 48000 p q 35250 250 := by decide +kernel
theorem b35500 : block moves table 48000 p q 35500 250 := by decide +kernel
theorem b35750 : block moves table 48000 p q 35750 250 := by decide +kernel
theorem s23 : Seg 34500 36000 :=
  (joinSeg (joinSeg (singleSeg b34500) (joinSeg (singleSeg b34750) (singleSeg b35000))) (joinSeg (singleSeg b35250) (joinSeg (singleSeg b35500) (singleSeg b35750))))

end Dice.Big
