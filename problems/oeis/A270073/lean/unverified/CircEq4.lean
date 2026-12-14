import RotorPrimeTest4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

variable {F : Type} [Field F]
lemma solve {x y z u : F} (hn : x^2+y^2+z^2+u^2=0) (hx : x^2+y^2≠0) :
    ∃ r s : F, r^2+s^2= -1 ∧ x+z*r+u*s=0 ∧ -y-z*s+u*r=0 ∧
      x*r-z+y*s=0 ∧ x*s-u-y*r=0 := by
  refine ⟨(x*z-y*u)/(x^2+y^2),(x*u+y*z)/(x^2+y^2),?_,?_,?_,?_,?_⟩
  · field_simp
    linear_combination (x^2+y^2)*hn
  · field_simp
    linear_combination x*hn
  · field_simp
    linear_combination -y*hn
  · field_simp; ring
  field_simp; ring

def chart {R : Type} [CommRing R] (i : Fin 3) (r u : R) : ℍ[R] :=
  match i with
  | 0 => ⟨1,0,r,u⟩
  | 1 => ⟨1,u,0,r⟩
  | 2 => ⟨1,r,u,0⟩

lemma chart_norm {R : Type} [CommRing R] (i : Fin 3) (r u : R) :
    normSq (chart i r u)=1+r^2+u^2 := by
  rw [normSq_def']
  fin_cases i <;> simp [chart] <;> ring


end FourSquareRefinement.Circle
