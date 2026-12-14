import BladeGram
namespace FourSquareRefinement.Blade

def Inc (f : Spin) (s : Six) :=
  s.u*f.c=s.p*f.b-s.r*f.a ∧ s.u*f.d=s.q*f.b-s.j*f.a ∧
  s.v*f.a=s.q*f.c-s.p*f.d ∧ s.v*f.b=s.j*f.c-s.r*f.d

lemma inc (f g : Spin) : Inc f (wedge f g) := by
  simp only [Inc,wedge]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma necessary {s : Six} (hs : 0 < area s) (hr : rel s=0) :
    ∃ f, Inc f s ∧ 0 < wt f ∧ 3*wt f^2 ≤ 4*area s := by
  obtain ⟨f,g,rfl,hf,hb⟩ := reduce hs hr
  exact ⟨f,inc f g,hf,hb⟩

lemma sufficient {f : Spin} {s : Six} (h : Inc f s) (hf : 0 < wt f) : rel s=0 := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have ha : rel s*f.a=0 := by unfold rel; linear_combination s.u*h3+s.q*h1-s.p*h2
  have hb : rel s*f.b=0 := by unfold rel; linear_combination s.u*h4+s.j*h1-s.r*h2
  have hc : rel s*f.c=0 := by unfold rel; linear_combination s.v*h1+s.p*h4-s.r*h3
  have hd : rel s*f.d=0 := by unfold rel; linear_combination s.v*h2+s.q*h4-s.j*h3
  by_contra hn
  have ha' := (mul_eq_zero.mp ha).resolve_left hn
  have hb' := (mul_eq_zero.mp hb).resolve_left hn
  have hc' := (mul_eq_zero.mp hc).resolve_left hn
  have hd' := (mul_eq_zero.mp hd).resolve_left hn
  simp [wt,ha',hb',hc',hd'] at hf

structure Grid where
  A : ℤ
  E : ℤ
  U : ℤ
  V : ℤ

def coords (δ r s : ℤ) (p : Grid) : Six :=
  ⟨p.U,δ*(p.E-s),r-p.A,-p.A-r,-p.E-s,-p.V⟩

lemma coordsRel (δ r s : ℤ) (p : Grid) :
    rel (coords δ r s p)=p.A^2+δ*p.E^2-p.U*p.V-(r^2+δ*s^2) := by
  simp only [rel,coords]
  ring

lemma coordsArea {δ : ℤ} (h : δ^2=36) (r s : ℤ) (p : Grid) :
    area (coords δ r s p)=6*(p.U^2+p.V^2+2*p.A^2+2*r^2+12*p.E^2+12*s^2) := by
  simp only [area,coords]
  linear_combination (p.E-s)^2*h

end FourSquareRefinement.Blade
