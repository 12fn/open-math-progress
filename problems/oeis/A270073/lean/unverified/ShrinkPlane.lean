import RepairAny
namespace FourSquareRefinement.Path
open Point

variable {x y z w t : ℤ}

lemma planeBound (hq : x*y+2*z*w=t^2) (hx : 0<x) (ht : 4*t^2 ≤ x^2)
    (hd : 4*(x*z-2*w*y)^2 ≤ (x^2+4*w^2)^2) :
    16*(y^2+z^2) ≤ 5*x^2+16*w^2 := by
  let P := x^2+4*w^2
  have h₁ : (4*t^2)*(4*t^2) ≤ x^2*P :=
    mul_le_mul ht (by unfold P; nlinarith) (by positivity) (sq_nonneg _)
  have he : P*(y^2+z^2)=t^2*t^2+(x*z-2*w*y)^2 := by
    rw [← hq]
    unfold P
    ring
  apply le_of_mul_le_mul_left _ (show 0 < P by unfold P; positivity)
  unfold P at *
  linear_combination 16*he+h₁+4*hd

lemma project (hq : x*y+2*z*w=t^2) (hx : 0<x) (ht : 4*t^2 ≤ x^2) :
    ∃ h : ℤ, 16*((y+2*h*w)^2+(z-h*x)^2) ≤ 5*x^2+16*w^2 := by
  obtain ⟨h,hh⟩ := rounded (show x^2+4*w^2≠0 by positivity) (x*z-2*w*y)
  refine ⟨h,planeBound (by linear_combination hq) hx ht ?_⟩
  linear_combination hh

lemma projected (hq : x*y+2*z*w=t^2) (hx : 0<x) (hy : x ≤ y) (hw : |w| ≤ y)
    (hz : |w| ≤ z) :
    ∃ j h : ℤ, let p := Point.mk x y z w t
      let q := shear (shear p j .a) h .c
      4*q.t^2 ≤ x^2 ∧ 6*q.N ≤ 5*p.N := by
  obtain ⟨j,hj⟩ := rounded hx.ne' t
  obtain ⟨h,hh⟩ := project (y:=y-2*j*t+j^2*x) (z:=z) (w:=w)
    (by linear_combination hq) hx hj
  have h₁ : x^2 ≤ y^2 := by gcongr
  have h₂ : w^2 ≤ y^2 := by rw [← sq_abs]; gcongr
  have h₃ : w^2 ≤ z^2 := by rw [← sq_abs]; gcongr
  refine ⟨j,h,hj,?_⟩
  simp only [shear,N]
  linarith only [hh,h₁,h₂,h₃,sq_nonneg y]

end FourSquareRefinement.Path
