import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b12000 : block moves table 48000 p q 12000 250 := by decide +kernel
theorem b12250 : block moves table 48000 p q 12250 250 := by decide +kernel
theorem b12500 : block moves table 48000 p q 12500 250 := by decide +kernel
theorem b12750 : block moves table 48000 p q 12750 250 := by decide +kernel
theorem b13000 : block moves table 48000 p q 13000 250 := by decide +kernel
theorem b13250 : block moves table 48000 p q 13250 250 := by decide +kernel
theorem s8 : Seg 12000 13500 :=
  (joinSeg (joinSeg (singleSeg b12000) (joinSeg (singleSeg b12250) (singleSeg b12500))) (joinSeg (singleSeg b12750) (joinSeg (singleSeg b13000) (singleSeg b13250))))

end Dice.Big
