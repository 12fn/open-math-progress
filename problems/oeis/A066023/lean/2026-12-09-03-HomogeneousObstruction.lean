import Mathlib
namespace A066023Investigation
lemma homogeneous_gap_false :
    Nat.Coprime 183 20 ∧ 6*20 < 183 ∧ 183 < (6:ℕ)^3 ∧
    183^7+20^7 = (24552595271:ℕ)*(6^7+1) := by norm_num
lemma vieta_height_obstruction :
    (17*2*(35:ℚ)^2-11^3*35+17^3+2*11=0) ∧
    ((17^3+2*11)/(17*2*35:ℚ)=141/34) ∧ (35:ℕ)<141 := by norm_num
end A066023Investigation
