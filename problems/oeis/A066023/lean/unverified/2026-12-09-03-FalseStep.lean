import Mathlib
namespace A066023Investigation

/-- The primitive divisor chart alone does not imply the seventh-power root condition. -/
lemma primitive_chart_insufficient :
    let n : ℕ := 35
    let A : ℕ := 17
    let L : ℕ := 11
    let m : ℕ := 27728
    let S := A*n^2+L
    let D : ℕ := 3087891
    n^7+1 = D*S ∧ D^2 < n^9 ∧
    A.Coprime L ∧ 0 < L ∧ L < A ∧ A < n ∧ n < A^2 ∧ n*A < L^3 ∧
    S ∣ A^7+L^7 ∧ S ∣ n^7+1 ∧ m*S+A = L*n^5 ∧ n < m ∧ m < n^3 ∧
    ¬ n^7+1 ∣ m^7+1 := by
  norm_num

/-- Two nearby powers of an odd exponent need not have the proposed cubic gap. -/
lemma fifth_power_gap_false :
    6^5+1 ∣ (118:ℕ)^5+1 ∧ 6<118 ∧ 118<6^3 := by norm_num

end A066023Investigation
#print axioms A066023Investigation.primitive_chart_insufficient
