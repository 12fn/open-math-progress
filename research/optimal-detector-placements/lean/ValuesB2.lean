import Model

open Finset

namespace DetectorPlacement

/-! Exact values, one kernel computation per representative. -/

lemma ltB5 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 0, 1, 1, 2] < 10884023844864 := by decide +kernel
lemma ltB6 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 0, 1, 2, 3] < 10884023844864 := by decide +kernel
lemma ltB7 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 1, 1, 1, 1] < 10884023844864 := by decide +kernel
lemma ltB8 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 1, 1, 1, 2] < 10884023844864 := by decide +kernel
lemma ltB9 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 1, 1, 2, 2] < 10884023844864 := by decide +kernel
lemma ltB10 : ival 8 16 23 1 ![0, 0, 0, 0, 0, 1, 1, 2, 3] < 10884023844864 := by decide +kernel

end DetectorPlacement
