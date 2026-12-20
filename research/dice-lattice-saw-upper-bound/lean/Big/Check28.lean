import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b42000 : block moves table 48000 p q 42000 250 := by decide +kernel
theorem b42250 : block moves table 48000 p q 42250 250 := by decide +kernel
theorem b42500 : block moves table 48000 p q 42500 250 := by decide +kernel
theorem b42750 : block moves table 48000 p q 42750 250 := by decide +kernel
theorem b43000 : block moves table 48000 p q 43000 250 := by decide +kernel
theorem b43250 : block moves table 48000 p q 43250 250 := by decide +kernel
theorem s28 : Seg 42000 43500 :=
  (joinSeg (joinSeg (singleSeg b42000) (joinSeg (singleSeg b42250) (singleSeg b42500))) (joinSeg (singleSeg b42750) (joinSeg (singleSeg b43000) (singleSeg b43250))))

end Dice.Big
