import PivotNE5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

lemma pivot_bound (f : Spin) : 8*pivot f^2≤f.H^2 := by
  have he : f.H^2-8*pivot f^2 =
      (2*(f.a^2+f.c^2)-(f.b^2+f.d^2))^2+8*(f.a*f.d+f.b*f.c)^2 := by
    unfold H pivot
    ring
  exact sub_nonneg.mp (by rw [he];positivity)

def A (f : Spin) := 4*pivot f^2+4*f.a^4+f.d^4
def B (f : Spin) := -(4*f.a^2*f.c^2+f.b^2*f.d^2)
def C (f : Spin) := 4*pivot f^2+4*f.c^4+f.b^4
def cost (f : Spin) (x y : ℤ) := 4*pivot f^2*(x^2+y^2)+4*left f x y^2+right f x y^2

lemma det (f : Spin) : A f*C f-B f^2=4*pivot f^2*f.K := by
  unfold A B C K pivot
  ring

lemma form (f : Spin) (x y : ℤ) :
    cost f x y=A f*x^2+2*B f*x*y+C f*y^2 := by
  unfold cost A B C left right
  ring

lemma complete (f : Spin) (x y : ℤ) :
    A f*cost f x y=(A f*x+B f*y)^2+4*pivot f^2*f.K*y^2 := by
  rw [form]
  linear_combination y^2*det f

end FourSquareRefinement.Sector
