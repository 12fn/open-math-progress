import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b31500 : block moves table 48000 p q 31500 250 := by decide +kernel
theorem b31750 : block moves table 48000 p q 31750 250 := by decide +kernel
theorem b32000 : block moves table 48000 p q 32000 250 := by decide +kernel
theorem b32250 : block moves table 48000 p q 32250 250 := by decide +kernel
theorem b32500 : block moves table 48000 p q 32500 250 := by decide +kernel
theorem b32750 : block moves table 48000 p q 32750 250 := by decide +kernel
theorem s21 : Seg 31500 33000 :=
  (joinSeg (joinSeg (singleSeg b31500) (joinSeg (singleSeg b31750) (singleSeg b32000))) (joinSeg (singleSeg b32250) (joinSeg (singleSeg b32500) (singleSeg b32750))))

end Dice.Big
