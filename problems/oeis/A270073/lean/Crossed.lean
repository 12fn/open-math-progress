import Companion
namespace FourSquareRefinement.Spin

lemma crossPolar {p q : Point} {f g h j : Spin}
    (hp : f.Produces h p) (hq : g.Produces j q) (ho : f.omegaPair g=0) :
    p.polar q= -(g.omegaPair h)*(f.omegaPair j) := by
  obtain ⟨hf,hx,hy,hz,hw,ht⟩ := hp
  obtain ⟨hg,jx,jy,jz,jw,jt⟩ := hq
  rw [Point.polar,← hx,← jx,← hy,← jy,← hz,← jz,mul_right_comm 2 _ q.w,
    ← jw,← hw,← ht,← jt]
  simp only [X,Y,Z,W,T,omegaPair] at *
  linear_combination (g.a*j.b-g.b*j.a)*hf - (f.c*h.d-f.d*h.c)*hg -
    (h.a*j.b-h.b*j.a+h.c*j.d-h.d*j.c)*ho

lemma negative {v : Point} {g f : Spin} (h : g.Produces f v) :
    f.Produces (g.addMul g (-1) 0) v := by
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  simp only [Produces,omegaPair,X,Y,Z,W,T,addMul] at *
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination ho
  · linear_combination hx
  · linear_combination hy
  · linear_combination hz
  · linear_combination hw
  · linear_combination ht

lemma shifted {v : Point} {g f : Spin} (h : g.Produces f v) :
    (f.addMul g 1 1).Produces f v := by
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  simp only [Produces,omegaPair,X,Y,Z,W,T,addMul] at *
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination ho
  · linear_combination hx
  · linear_combination hy
  · linear_combination hz
  · linear_combination hw
  · linear_combination ht

end FourSquareRefinement.Spin
