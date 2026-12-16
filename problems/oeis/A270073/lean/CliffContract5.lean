import CliffPrim5
namespace FourSquareRefinement.Clifford
open Spin Point
variable {v u : Point} {f g : Spin}

def contract (v : Point) (g : Spin) : Spin :=
  ⟨g.b*v.t+g.c*v.z-g.d*v.y,-g.a*v.t-g.c*v.x-2*g.d*v.w,
    -g.a*v.z+g.b*v.x-g.d*v.t,g.a*v.y+2*g.b*v.w+g.c*v.t⟩

lemma produce (h : pair g f=1) (hv : J v f=zero) :
    f.Produces (contract v g) v := by
  simp only [J,zero,Spin.mk.injEq] at hv
  obtain ⟨a,b,c,d⟩ := hv
  unfold pair at h
  simp only [Produces,contract,omegaPair,Spin.X,Spin.Y,Spin.Z,Spin.W,Spin.T]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination -g.c*c-g.d*d-g.a*a-g.b*b
  · linear_combination v.x*h-g.a*c-g.d*b
  · linear_combination v.y*h+g.b*d+g.c*a
  · linear_combination v.z*h-g.b*c+g.d*a
  · linear_combination 2*v.w*h-g.a*d+g.c*b
  linear_combination v.t*h-g.a*a-g.b*b

theorem common (hv : v.Q=0) (hu : u.Q=0) (h : v.polar u=0) (hd : 0<v.delta u) :
    ∃ f g i j : Spin, pair g f=1 ∧ f.Produces i v ∧ f.Produces j u := by
  obtain ⟨f,g,hg,h₁,h₂⟩ := kernel hv hu h hd
  exact ⟨f,g,_,_,hg,produce hg h₁,produce hg h₂⟩

end FourSquareRefinement.Clifford
