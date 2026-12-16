import PivotUnit5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma two_divides (he : cost f x y=4*pivot f^2*n) :
    2*pivot f ∣ A f*x+B f*y ∧ 2*pivot f ∣ C f*y+B f*x := by
  have h := complete f x y
  rw [he] at h
  have h' : C f*cost f x y=(C f*y+B f*x)^2+4*pivot f^2*f.K*x^2 := by
    rw [form]
    linear_combination x^2*det f
  rw [he] at h'
  constructor <;> apply (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
  · exact ⟨A f*n-f.K*y^2,by linear_combination -h⟩
  exact ⟨C f*n-f.K*x^2,by linear_combination -h'⟩

lemma divisibility (he : cost f x y=4*pivot f^2*n) :
    pivot f ∣ A f*left f x y ∧ pivot f ∣ C f*left f x y := by
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩ := two_divides he
  constructor
  · refine ⟨(4*pivot f*f.c^2-f.d^2*(f.c*f.d+f.a*f.b))*y-2*f.a^2*r,?_⟩
    simp only [A,B,left,pivot] at hr ⊢
    linear_combination -f.a^2*hr
  refine ⟨2*f.c^2*s-(4*pivot f*f.a^2+f.b^2*(f.a*f.b+f.c*f.d))*x,?_⟩
  simp only [C,B,left,pivot] at hs ⊢
  linear_combination f.c^2*hs

lemma primitive_good (hp : pivot f≠0) (hs : 0≤x*y)
    (he : cost f x y=4*pivot f^2*n) (r s t : ℤ)
    (h : r*A f+s*C f+t*pivot f=1) : Good n := by
  apply Fits.good (f:=f) (x:=x) (y:=y)
  apply fits_left hp hs _ he
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := divisibility he
  exact ⟨r*a+s*b+t*left f x y,by linear_combination r*ha+s*hb-left f x y*h⟩

end FourSquareRefinement.Sector
