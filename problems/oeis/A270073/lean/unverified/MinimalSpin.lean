import Incidence
namespace FourSquareRefinement.Spin

lemma shortK {p : Point} (hq : p.Q=0) (hn : 0 < p.N) :
    ∃ f : Spin, f.Contains p ∧ 0 < f.H ∧ 3*f.H^2 ≤ 32*p.N ∧
      0 < f.K ∧ f.K ≤ 12*p.N ∧ ¬3 ∣ f.K := by
  obtain ⟨f,g,h,hf,hb,hmin⟩ := reduced hq hn
  refine ⟨f,⟨g,h⟩,hf,hb,Kpos hf,by linarith [Kbound f],?_⟩
  intro hd
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := Kmod f hd
  let v := Spin.mk a b c d
  have he : v.Produces (g.addMul g 3 0) p := by
    simp only [Produces,v,omegaPair,X,Y,Z,W,T,addMul,ha,hb,hc,hd] at h ⊢
    obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith
  have hm := hmin _ _ he
  have hv : f.H=9*v.H := by simp only [H,v,ha,hb,hc,hd]; ring
  linarith

lemma dualAdjusted (f : Spin) :
    ∃ h j : Spin, f.omegaPair h=0 ∧ f.omegaPair j=0 ∧ h.omegaPair j=1 ∧ 2 ∣ f.W j := by
  obtain ⟨h,j,hh,hj,hp⟩ := dual f
  by_cases he : 2 ∣ f.W j
  · exact ⟨h,j,hh,hj,hp,he⟩
  by_cases hd : 2 ∣ f.W h
  · refine ⟨j.addMul h (-1) 0,h,?_,hh,?_,hd⟩
    · simp only [omegaPair,addMul] at *; linear_combination -hj
    · simp only [omegaPair,addMul] at *; linear_combination hp
  refine ⟨h,j.addMul h 1 (-1),hh,?_,?_,?_⟩
  · simp only [omegaPair,addMul] at *; linear_combination hj-hh
  · simp only [omegaPair,addMul] at *; linear_combination hp
  rw [show f.W (j.addMul h 1 (-1)) = f.W j-f.W h by simp only [W,addMul]; ring]
  omega

lemma spanX {f g h j : Spin} (hg : f.omegaPair g=0) (hh : f.omegaPair h=0)
    (hj : f.omegaPair j=0) (he : h.omegaPair j=1) :
    f.X g = (g.omegaPair j)*f.X h + (h.omegaPair g)*f.X j := by
  simp only [omegaPair,X] at *
  linear_combination - (f.b*g.c-f.c*g.b)*he - (h.b*j.c-h.c*j.b)*hg + (g.b*j.c-g.c*j.b)*hh - (g.b*h.c-g.c*h.b)*hj

lemma spanY {f g h j : Spin} (hg : f.omegaPair g=0) (hh : f.omegaPair h=0)
    (hj : f.omegaPair j=0) (he : h.omegaPair j=1) :
    f.Y g = (g.omegaPair j)*f.Y h + (h.omegaPair g)*f.Y j := by
  simp only [omegaPair,Y] at *
  linear_combination - (f.a*g.d-f.d*g.a)*he - (h.a*j.d-h.d*j.a)*hg + (g.a*j.d-g.d*j.a)*hh - (g.a*h.d-g.d*h.a)*hj

lemma spanZ {f g h j : Spin} (hg : f.omegaPair g=0) (hh : f.omegaPair h=0)
    (hj : f.omegaPair j=0) (he : h.omegaPair j=1) :
    f.Z g = (g.omegaPair j)*f.Z h + (h.omegaPair g)*f.Z j := by
  simp only [omegaPair,Z] at *
  linear_combination - (f.c*g.a-f.a*g.c)*he - (h.c*j.a-h.a*j.c)*hg + (g.c*j.a-g.a*j.c)*hh - (g.c*h.a-g.a*h.c)*hj

lemma spanW {f g h j : Spin} (hg : f.omegaPair g=0) (hh : f.omegaPair h=0)
    (hj : f.omegaPair j=0) (he : h.omegaPair j=1) :
    f.W g = (g.omegaPair j)*f.W h + (h.omegaPair g)*f.W j := by
  simp only [omegaPair,W] at *
  linear_combination - (f.b*g.d-f.d*g.b)*he - (h.b*j.d-h.d*j.b)*hg + (g.b*j.d-g.d*j.b)*hh - (g.b*h.d-g.d*h.b)*hj

lemma spanT {f g h j : Spin} (hg : f.omegaPair g=0) (hh : f.omegaPair h=0)
    (hj : f.omegaPair j=0) (he : h.omegaPair j=1) :
    f.T g = (g.omegaPair j)*f.T h + (h.omegaPair g)*f.T j := by
  simp only [omegaPair,T] at *
  linear_combination - (f.c*g.d-f.d*g.c)*he - (h.c*j.d-h.d*j.c)*hg + (g.c*j.d-g.d*j.c)*hh - (g.c*h.d-g.d*h.c)*hj + (h.a*j.b-h.b*j.a+h.c*j.d-h.d*j.c)*hg - (g.a*j.b-g.b*j.a+g.c*j.d-g.d*j.c)*hh + (g.a*h.b-g.b*h.a+g.c*h.d-g.d*h.c)*hj

end FourSquareRefinement.Spin
