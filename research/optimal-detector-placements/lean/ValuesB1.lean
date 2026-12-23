import Model

open Finset

namespace DetectorPlacement

/-! Exact values, one kernel computation per representative. -/

lemma valB : ival 8 16 23 1 gB = 10884023844864 := by decide +kernel
lemma ltB0 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 0, 0, 0, 0] < 10884023844864 := by decide +kernel
lemma ltB1 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 0, 0, 0, 1] < 10884023844864 := by decide +kernel
lemma ltB2 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 0, 0, 1, 1] < 10884023844864 := by decide +kernel
lemma ltB3 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 0, 0, 1, 2] < 10884023844864 := by decide +kernel
lemma ltB4 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 0, 1, 1, 1] < 10884023844864 := by decide +kernel

end DetectorPlacement
