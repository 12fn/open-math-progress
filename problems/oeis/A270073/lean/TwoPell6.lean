import TwoOdd6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}

def Pell (D : ℤ) : Prop :=
  ∃ u v : ℤ, u%2=1 ∧ v%2=1 ∧ |u^2-D*v^2|=4

def turn (X Y u v : ℤ) : Spin := ⟨u,u,X*v,Y*v⟩

open PivotMin

lemma turn_det (X Y u v : ℤ) : pivot (turn X Y u v)=u^2-X*Y*v^2 := by
  simp only [pivot,turn];ring

lemma turn_form (X Y u v a c : ℤ) :
    (X*v*a+u*c)^2*Y-(u*a+Y*v*c)^2*X=
    pivot (turn X Y u v)*(c^2*Y-a^2*X) := by rw [turn_det];ring

def Doubles (g f : Spin) := g.a=2*f.a ∧ g.b=2*f.b ∧ g.c=2*f.c ∧ g.d=2*f.d

lemma Doubles.value (h : Doubles g f) (x y : ℤ) :
    pivot g=4*pivot f ∧ Sector.left g x y=4*Sector.left f x y ∧
    Sector.right g x y=4*Sector.right f x y := by
  simp only [pivot,Sector.left,Sector.right,h.1,h.2.1,h.2.2.1,h.2.2.2]
  and_intros <;> ring

lemma Data.transport {X Y k : ℤ} (h : Data n (k*X) (k*Y) f z w)
    (hp : |u^2-X*Y*v^2|=4) (he : Doubles (prod (turn X Y u v) f) g) :
    Data n (k*X) (k*Y) g z w := by
  obtain ⟨hm,hl,hr⟩ := he.value X Y
  rw [product_det] at hm
  have hab := congrArg abs hm
  rw [abs_mul,abs_mul,turn_det,hp,h.det] at hab
  change (X*v*f.a+u*f.c)^2*Y-(u*f.a+Y*v*f.c)^2*X=_ at hl
  change (X*v*f.d+u*f.b)^2*Y-(u*f.d+Y*v*f.b)^2*X=_ at hr
  rw [turn_form] at hl hr
  refine ⟨by norm_num at hab;omega,?_,?_,h.N⟩
  · have e := h.L
    unfold Sector.left at hl e ⊢
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination pivot (turn X Y u v)*e - k*hl + z*hm
  have e := h.R
  unfold Sector.right at hr e ⊢
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination pivot (turn X Y u v)*e - k*hr + 2*w*hm

end FourSquareRefinement.TwoPivot
