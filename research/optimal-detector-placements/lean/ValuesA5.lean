import Model

open Finset

namespace DetectorPlacement

/-! Exact values, one kernel computation per representative. -/

lemma ltA24 : ival 5 19 8 16 ![0, 0, 0, 1, 2, 3, 4, 5, 6] < 4151433454659 := by decide +kernel
lemma ltA25 : ival 5 19 8 16 ![0, 0, 1, 1, 2, 2, 3, 3, 4] < 4151433454659 := by decide +kernel
lemma ltA26 : ival 5 19 8 16 ![0, 0, 1, 1, 2, 2, 3, 4, 5] < 4151433454659 := by decide +kernel
lemma ltA27 : ival 5 19 8 16 ![0, 0, 1, 1, 2, 3, 4, 5, 6] < 4151433454659 := by decide +kernel
lemma ltA28 : ival 5 19 8 16 ![0, 0, 1, 2, 3, 4, 5, 6, 7] < 4151433454659 := by decide +kernel
lemma ltA29 : ival 5 19 8 16 ![0, 1, 2, 3, 4, 5, 6, 7, 8] < 4151433454659 := by decide +kernel

end DetectorPlacement
