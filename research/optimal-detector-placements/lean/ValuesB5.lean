import Model

open Finset

namespace DetectorPlacement

/-! Exact values, one kernel computation per representative. -/

lemma ltB23 : ival 8 16 23 1 ![0, 0, 0, 1, 1, 2, 3, 4, 5] < 10884023844864 := by decide +kernel
lemma ltB24 : ival 8 16 23 1 ![0, 0, 0, 1, 2, 3, 4, 5, 6] < 10884023844864 := by decide +kernel
lemma ltB26 : ival 8 16 23 1 ![0, 0, 1, 1, 2, 2, 3, 4, 5] < 10884023844864 := by decide +kernel
lemma ltB27 : ival 8 16 23 1 ![0, 0, 1, 1, 2, 3, 4, 5, 6] < 10884023844864 := by decide +kernel
lemma ltB28 : ival 8 16 23 1 ![0, 0, 1, 2, 3, 4, 5, 6, 7] < 10884023844864 := by decide +kernel
lemma ltB29 : ival 8 16 23 1 ![0, 1, 2, 3, 4, 5, 6, 7, 8] < 10884023844864 := by decide +kernel

end DetectorPlacement
