import PivotMinTest5
namespace FourSquareRefinement.PivotMin
open Sector Spin
variable {f g : Spin} {v : Point} {a b c D : ℤ}

def prod (f g : Spin) : Spin := ⟨f.a*g.a+f.d*g.c,f.c*g.d+f.b*g.b,
  f.c*g.a+f.b*g.c,f.a*g.d+f.d*g.b⟩

lemma product_det (f g : Spin) : pivot (prod f g)=pivot f*pivot g := by
  simp only [pivot,prod];ring

def inv (g : Spin) : Spin := ⟨g.b,g.a,-g.c,-g.d⟩

lemma inv_det (g : Spin) : pivot (inv g)=pivot g := by simp only [pivot,inv];ring

lemma recover (h : pivot g=1) (f : Spin) : prod (prod f g) (inv g)=f := by
  unfold pivot at h
  obtain ⟨a,b,c,d⟩ := f
  simp only [prod,inv,Spin.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination a*h
  · linear_combination b*h
  · linear_combination c*h
  linear_combination d*h

theorem triangle (hf : pivot f≠0) :
    ∃ (e k h : ℤ) (u : Spin), e*k=pivot f ∧ 2*|h|≤|e| ∧
      pivot u=1 ∧ prod f u=⟨e,k,0,h⟩ := by
  obtain ⟨k,C,B,i,j,hc,hb,hu⟩ := splitPair f.c f.b
  let e := f.a*B-f.d*C
  have he : e*k=pivot f := by unfold e pivot;rw [hc,hb];ring
  have he' : e≠0 := by intro h;rw [h,zero_mul] at he;exact hf he.symm
  obtain ⟨r,hr⟩ := center_signed he' (f.a*i+f.d*j)
  refine ⟨e,k,_,⟨B,j+r*C,-C,i-r*B⟩,he,hr,?_,?_⟩
  · simp only [pivot];linear_combination hu
  simp only [prod,Spin.mk.injEq,hc,hb,e]
  refine ⟨by ring,?_,by ring,by ring⟩
  linear_combination k*hu

end FourSquareRefinement.PivotMin
