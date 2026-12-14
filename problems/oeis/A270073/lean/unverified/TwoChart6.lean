import TwoRows6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}
open PivotMin
variable {s : State}


def chart (x y : ℤ) (s : State) (f : Spin) :=
  pivot f=2 ∧ base x y f=scaled 2 s

lemma rowA (x v : ℤ) :
    chart x (2*v) ⟨-2*x,0,v⟩ ⟨2,1,0,0⟩ := by
  simp [chart,pivot,base,scaled,Sector.left,Sector.right,Sector.cross];ring

lemma rowB (u y : ℤ) :
    chart (2*u) y ⟨-u,0,2*y⟩ ⟨1,2,0,0⟩ := by
  simp [chart,pivot,base,scaled,Sector.left,Sector.right,Sector.cross];ring

lemma rowC (x v : ℤ) :
    chart x (2*v+x) ⟨-2*x,x,v⟩ ⟨2,1,0,-1⟩ ∧
    chart x (2*v+x) ⟨-2*x,-x,v⟩ ⟨2,1,0,1⟩ := by
  simp [chart,pivot,base,scaled,Sector.left,Sector.right,Sector.cross]
  ring

lemma seed.chart {s : State} (h : seed x y s) : ∃ r, TwoPivot.chart x y s r := by
  obtain ⟨A,B,C⟩ := s
  simp only [seed] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨ha,rfl,rfl⟩|⟨rfl,hb,hc⟩
  · exact ⟨_,rowA _ _⟩
  · rw [show x=2*(-A) by omega]
    exact ⟨_,by simpa using rowB (-A) y⟩
  rw [show y=2*C+x by omega]
  rcases hb with rfl|rfl
  · exact ⟨_,(rowC _ _).1⟩
  exact ⟨_,(rowC _ _).2⟩

end FourSquareRefinement.TwoPivot
