import PivotTri5
namespace FourSquareRefinement.PivotMin
open Sector Spin
variable {f g : Spin} {v : Point} {a b c D : ℤ}

open River
def change (s : State) (g : Spin) : State :=
  ⟨s.A*g.a^2+2*s.B*g.a*g.c+s.C*g.c^2,
   s.A*g.a*g.d+s.B*(g.a*g.b+g.c*g.d)+s.C*g.c*g.b,
   s.A*g.d^2+2*s.B*g.d*g.b+s.C*g.b^2⟩

def scaled (m : ℤ) (s : State) : State := ⟨m*s.A,m*s.B,m*s.C⟩

lemma scaled_change (m : ℤ) (s : State) (g : Spin) :
    change (scaled m s) g=scaled m (change s g) := by
  simp only [change,scaled,State.mk.injEq];and_intros <;> ring

lemma basis_change (f g : Spin) (x y : ℤ) :
    base x y (prod f g)=change (base x y f) g := by
  simp only [base,change,prod,Sector.left,Sector.right,Sector.cross,State.mk.injEq]
  and_intros <;> ring

lemma discriminant (s : State) (g : Spin) :
    River.disc (change s g)=River.disc s * pivot g^2 := by
  simp only [River.disc,change,pivot];ring

def matrix (v : Point) : State := ⟨v.z,v.t,2*v.w⟩

lemma convert (h : f.Contains v) :
    base v.x v.y f=scaled (pivot f) (matrix v) := by
  obtain ⟨h₁,h₂,h₃⟩ := coords (kernel h.choose_spec)
  simp only [base,scaled,matrix,State.mk.injEq]
  exact ⟨h₁.symm,h₃.symm,by linarith⟩

end FourSquareRefinement.PivotMin
