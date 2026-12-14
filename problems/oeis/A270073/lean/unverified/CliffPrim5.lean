import CliffGram5
namespace FourSquareRefinement.Clifford
open Spin Point
variable {v u : Point} {f g : Spin}

def pair (f g : Spin) := f.a*g.a+f.b*g.b+f.c*g.c+f.d*g.d

lemma primitive (hn : f≠zero) : ∃ (m : ℤ) (s t : Spin), m≠0 ∧ f=scale m s ∧ pair t s=1 := by
  obtain ⟨k,a,b,c,x,y,z,ha,hb,hc,h⟩ := splitTriple f.a f.b f.c
  obtain ⟨m,u,d,v,w,hu,hd,he⟩ := splitPair k f.d
  have hf : f=scale m ⟨u*a,u*b,u*c,d⟩ := by
    cases f
    simp only [scale,Spin.mk.injEq]
    exact ⟨by rw [← mul_assoc,← hu];exact ha,by rw [← mul_assoc,← hu];exact hb,
      by rw [← mul_assoc,← hu];exact hc,hd⟩
  refine ⟨m,_,⟨v*x,v*y,v*z,w⟩,?_,hf,?_⟩
  · intro e; apply hn; rw [hf]; simp [e,scale,zero]
  simp only [pair]
  linear_combination v*u*h+he

lemma unscale {m : ℤ} (hm : m≠0) (h : J v (scale m f)=zero) : J v f=zero := by
  have he : J v (scale m f)=scale m (J v f) := by
    simp only [scale,J,Spin.mk.injEq]
    and_intros <;> ring
  rw [he] at h
  generalize J v f=x at h ⊢
  cases x
  simpa [scale,zero,hm] using h

lemma kernel (hv : v.Q=0) (hu : u.Q=0) (h : v.polar u=0) (hd : 0<v.delta u) :
    ∃ f g, pair g f=1 ∧ J v f=zero ∧ J u f=zero := by
  obtain ⟨a,ha⟩ := nontrivial hd
  obtain ⟨m,f,g,hm,he,hg⟩ := primitive ha
  have hh := image hv hu h a
  rw [he] at hh
  exact ⟨f,g,hg,unscale hm hh.1,unscale hm hh.2⟩

end FourSquareRefinement.Clifford
