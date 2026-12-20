import Big.Table
namespace Dice.Big
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem b40500 : block moves table 48000 p q 40500 250 := by decide +kernel
theorem b40750 : block moves table 48000 p q 40750 250 := by decide +kernel
theorem b41000 : block moves table 48000 p q 41000 250 := by decide +kernel
theorem b41250 : block moves table 48000 p q 41250 250 := by decide +kernel
theorem b41500 : block moves table 48000 p q 41500 250 := by decide +kernel
theorem b41750 : block moves table 48000 p q 41750 250 := by decide +kernel
theorem s27 : Seg 40500 42000 :=
  (joinSeg (joinSeg (singleSeg b40500) (joinSeg (singleSeg b40750) (singleSeg b41000))) (joinSeg (singleSeg b41250) (joinSeg (singleSeg b41500) (singleSeg b41750))))

end Dice.Big
