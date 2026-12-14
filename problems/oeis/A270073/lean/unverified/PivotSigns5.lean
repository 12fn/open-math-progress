import PivotPath5
namespace FourSquareRefinement.PivotMin
open Sector Spin
variable {f g : Spin} {v : Point} {a b c d D : ℤ}

open River
lemma agree (h : a*b-c*d=1) :
    0≤a*c ∧ 0≤d*b ∨ a*c≤0 ∧ d*b≤0 := by
  have hh : 0≤(a*c)*(d*b) := by
    rw [show (a*c)*(d*b)=(c*d+1)*(c*d) by linear_combination c*d*h]
    rcases le_or_gt 0 (c*d) with ht|ht
    · exact mul_nonneg (by omega) ht
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) ht.le
  exact mul_nonneg_iff.mp hh

lemma abs_action (s : State) (h : a*b-c*d=1) :
    ∃ t : State, (t=s ∨ t=⟨s.A,-s.B,s.C⟩) ∧
      (change s ⟨a,b,c,d⟩).A=(change t ⟨|a|,|b|,|c|,|d|⟩).A ∧
      (change s ⟨a,b,c,d⟩).C=(change t ⟨|a|,|b|,|c|,|d|⟩).C := by
  rcases agree h with ⟨ha,hb⟩|⟨ha,hb⟩
  · refine ⟨s,.inl rfl,?_⟩
    simp only [change,sq_abs]
    rw [mul_assoc (2*s.B) |a|,mul_assoc (2*s.B) |d|,← abs_mul,← abs_mul,
      abs_of_nonneg ha,abs_of_nonneg hb]
    constructor <;> ring
  refine ⟨_,.inr rfl,?_⟩
  simp only [change,sq_abs]
  rw [mul_assoc (2* -s.B) |a|,mul_assoc (2* -s.B) |d|,← abs_mul,← abs_mul,
    abs_of_nonpos ha,abs_of_nonpos hb]
  constructor <;> ring

end FourSquareRefinement.PivotMin
