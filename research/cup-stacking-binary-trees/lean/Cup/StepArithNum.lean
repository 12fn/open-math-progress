/-
Step Theorem: the numerical hypotheses (N1)-(N7) of proof.md, Section 7 ([C7]), and the structural facts `WF`,
for the four data sets of asym.json, verified by kernel evaluation with exact rational arithmetic
(`decide +kernel`; no `native_decide`).
-/
import Cup.StepArithDefs

namespace Cup

set_option maxRecDepth 100000

theorem N1_case0 : (stepCase 0).N1 := by decide +kernel
theorem N1_case1 : (stepCase 1).N1 := by decide +kernel
theorem N1_case2 : (stepCase 2).N1 := by decide +kernel
theorem N1_case3 : (stepCase 3).N1 := by decide +kernel

/-- (N1) holds for all four residues. -/
theorem N1_holds (r : ℕ) (hr : r < 4) : (stepCase r).N1 := by
  interval_cases r
  · exact N1_case0
  · exact N1_case1
  · exact N1_case2
  · exact N1_case3

theorem N2_case0 : (stepCase 0).N2 := by decide +kernel
theorem N2_case1 : (stepCase 1).N2 := by decide +kernel
theorem N2_case2 : (stepCase 2).N2 := by decide +kernel
theorem N2_case3 : (stepCase 3).N2 := by decide +kernel

/-- (N2) holds for all four residues. -/
theorem N2_holds (r : ℕ) (hr : r < 4) : (stepCase r).N2 := by
  interval_cases r
  · exact N2_case0
  · exact N2_case1
  · exact N2_case2
  · exact N2_case3

theorem N3_case0 : (stepCase 0).N3 := by decide +kernel
theorem N3_case1 : (stepCase 1).N3 := by decide +kernel
theorem N3_case2 : (stepCase 2).N3 := by decide +kernel
theorem N3_case3 : (stepCase 3).N3 := by decide +kernel

/-- (N3) holds for all four residues. -/
theorem N3_holds (r : ℕ) (hr : r < 4) : (stepCase r).N3 := by
  interval_cases r
  · exact N3_case0
  · exact N3_case1
  · exact N3_case2
  · exact N3_case3

theorem N4_case0 : (stepCase 0).N4 := by decide +kernel
theorem N4_case1 : (stepCase 1).N4 := by decide +kernel
theorem N4_case2 : (stepCase 2).N4 := by decide +kernel
theorem N4_case3 : (stepCase 3).N4 := by decide +kernel

/-- (N4) holds for all four residues. -/
theorem N4_holds (r : ℕ) (hr : r < 4) : (stepCase r).N4 := by
  interval_cases r
  · exact N4_case0
  · exact N4_case1
  · exact N4_case2
  · exact N4_case3

theorem N5_case0 : (stepCase 0).N5 := by decide +kernel
theorem N5_case1 : (stepCase 1).N5 := by decide +kernel
theorem N5_case2 : (stepCase 2).N5 := by decide +kernel
theorem N5_case3 : (stepCase 3).N5 := by decide +kernel

/-- (N5) holds for all four residues. -/
theorem N5_holds (r : ℕ) (hr : r < 4) : (stepCase r).N5 := by
  interval_cases r
  · exact N5_case0
  · exact N5_case1
  · exact N5_case2
  · exact N5_case3

theorem N6_case0 : (stepCase 0).N6 := by decide +kernel
theorem N6_case1 : (stepCase 1).N6 := by decide +kernel
theorem N6_case2 : (stepCase 2).N6 := by decide +kernel
theorem N6_case3 : (stepCase 3).N6 := by decide +kernel

/-- (N6) holds for all four residues. -/
theorem N6_holds (r : ℕ) (hr : r < 4) : (stepCase r).N6 := by
  interval_cases r
  · exact N6_case0
  · exact N6_case1
  · exact N6_case2
  · exact N6_case3

theorem N7_case0 : (stepCase 0).N7 := by decide +kernel
theorem N7_case1 : (stepCase 1).N7 := by decide +kernel
theorem N7_case2 : (stepCase 2).N7 := by decide +kernel
theorem N7_case3 : (stepCase 3).N7 := by decide +kernel

/-- (N7) holds for all four residues. -/
theorem N7_holds (r : ℕ) (hr : r < 4) : (stepCase r).N7 := by
  interval_cases r
  · exact N7_case0
  · exact N7_case1
  · exact N7_case2
  · exact N7_case3

theorem WF_case0 : (stepCase 0).WF := by decide +kernel
theorem WF_case1 : (stepCase 1).WF := by decide +kernel
theorem WF_case2 : (stepCase 2).WF := by decide +kernel
theorem WF_case3 : (stepCase 3).WF := by decide +kernel

/-- (WF) holds for all four residues. -/
theorem WF_holds (r : ℕ) (hr : r < 4) : (stepCase r).WF := by
  interval_cases r
  · exact WF_case0
  · exact WF_case1
  · exact WF_case2
  · exact WF_case3

#print axioms N1_holds
#print axioms N2_holds
#print axioms N3_holds
#print axioms N4_holds
#print axioms N5_holds
#print axioms N6_holds
#print axioms N7_holds
#print axioms WF_holds

end Cup
