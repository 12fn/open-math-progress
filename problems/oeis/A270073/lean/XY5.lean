import Five5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma pair_eight (x y : ℤ) :
    ((x^2+y^2)%8=2 → x*y%2=1) ∧ ((x^2+y^2)%8=5 → x*y%4=2) := by
  have h := Circle.sq8 (x+y)
  rw [show (x+y)^2=x^2+y^2+2*(x*y) by ring] at h
  constructor <;> intro h' <;> omega

lemma classify (hn : v.N%8=7) (he : v.Q=0) :
    v.x*v.y%8=2 ∨ v.x*v.y%8=5 ∨ v.x*v.y%8=6 := by
  unfold N at hn
  have ha : (v.x^2+v.y^2)%8=2 ∧ (v.z^2+v.w^2)%8=5 ∨
      (v.x^2+v.y^2)%8=5 ∧ (v.z^2+v.w^2)%8=2 := by
    have h₁ := Circle.sq8 v.x
    have h₂ := Circle.sq8 v.y
    have h₃ := Circle.sq8 v.z
    have h₄ := Circle.sq8 v.w
    omega
  unfold Q at he
  rw [mul_assoc (2:ℤ)] at he
  have hb := pair_eight v.x v.y
  have hc := pair_eight v.z v.w
  have ht := Circle.sq8 v.t
  omega

lemma not_square (hn : v.N%8=7) (he : v.Q=0) : ¬IsSquare (v.x*v.y) := by
  rintro ⟨k,hk⟩
  have h := classify hn he
  rw [hk,← sq] at h
  have := Circle.sq8 k
  omega

end FourSquareRefinement.Sector
