import XY5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

def pivot (f : Spin) := f.a*f.b-f.c*f.d
def left (f : Spin) (x y : ℤ) := f.c^2*y-f.a^2*x
def right (f : Spin) (x y : ℤ) := f.b^2*y-f.d^2*x
def cross (f : Spin) (x y : ℤ) := f.b*f.c*y-f.a*f.d*x

lemma identity (f : Spin) (x y : ℤ) :
    cross f x y^2=pivot f^2*(x*y)+left f x y*right f x y := by
  unfold cross pivot left right;ring

lemma kernel (h : f.Produces g v) : Clifford.J v f=Clifford.zero := by
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  simp only [Clifford.J,Clifford.zero,Spin.mk.injEq,← hx,← hy,← hz,← ht,
    ← hw]
  unfold omegaPair at ho
  simp only [X,Y,Z,T,W]
  refine ⟨?_,?_,?_,?_⟩
  · ring
  · ring
  · linear_combination -f.c*ho
  linear_combination -f.d*ho

lemma coords (h : Clifford.J v f=Clifford.zero) :
    pivot f*v.z=left f v.x v.y ∧ 2*pivot f*v.w=right f v.x v.y ∧
      pivot f*v.t=cross f v.x v.y := by
  simp only [Clifford.J,Clifford.zero,Spin.mk.injEq] at h
  obtain ⟨a,b,c,d⟩ := h
  unfold pivot left right cross
  refine ⟨?_,?_,?_⟩
  · linear_combination f.c*a+f.a*c
  · linear_combination f.d*b+f.b*d
  linear_combination f.b*a+f.d*c

end FourSquareRefinement.Sector
