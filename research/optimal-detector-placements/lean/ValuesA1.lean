import Model

open Finset

namespace DetectorPlacement

/-! Exact values, one kernel computation per representative. -/

lemma valA : ival 5 19 8 16 gA = 4151433454659 := by decide +kernel
lemma ltA0 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 0, 0, 0, 0] < 4151433454659 := by decide +kernel
lemma ltA1 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 0, 0, 0, 1] < 4151433454659 := by decide +kernel
lemma ltA2 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 0, 0, 1, 1] < 4151433454659 := by decide +kernel
lemma ltA3 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 0, 0, 1, 2] < 4151433454659 := by decide +kernel
lemma ltA4 : ival 5 19 8 16 ![0, 0, 0, 0, 0, 0, 1, 1, 1] < 4151433454659 := by decide +kernel

end DetectorPlacement
