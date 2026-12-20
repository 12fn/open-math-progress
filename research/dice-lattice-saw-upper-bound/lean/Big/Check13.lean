import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b19500 : block moves table 48000 p q 19500 250 := by decide +kernel
theorem b19750 : block moves table 48000 p q 19750 250 := by decide +kernel
theorem b20000 : block moves table 48000 p q 20000 250 := by decide +kernel
theorem b20250 : block moves table 48000 p q 20250 250 := by decide +kernel
theorem b20500 : block moves table 48000 p q 20500 250 := by decide +kernel
theorem b20750 : block moves table 48000 p q 20750 250 := by decide +kernel
theorem s13 : Seg 19500 21000 :=
  (joinSeg (joinSeg (singleSeg b19500) (joinSeg (singleSeg b19750) (singleSeg b20000))) (joinSeg (singleSeg b20250) (joinSeg (singleSeg b20500) (singleSeg b20750))))

end Dice.Big
