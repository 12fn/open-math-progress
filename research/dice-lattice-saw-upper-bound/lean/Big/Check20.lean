import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b30000 : block moves table 48000 p q 30000 250 := by decide +kernel
theorem b30250 : block moves table 48000 p q 30250 250 := by decide +kernel
theorem b30500 : block moves table 48000 p q 30500 250 := by decide +kernel
theorem b30750 : block moves table 48000 p q 30750 250 := by decide +kernel
theorem b31000 : block moves table 48000 p q 31000 250 := by decide +kernel
theorem b31250 : block moves table 48000 p q 31250 250 := by decide +kernel
theorem s20 : Seg 30000 31500 :=
  (joinSeg (joinSeg (singleSeg b30000) (joinSeg (singleSeg b30250) (singleSeg b30500))) (joinSeg (singleSeg b30750) (joinSeg (singleSeg b31000) (singleSeg b31250))))

end Dice.Big
