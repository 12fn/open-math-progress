import Dilate
namespace FourSquareRefinement.Path
open Point

lemma cauchy (p : Point) : weight p ^ 2 ≤ 4*p.N := by
  obtain ⟨x,y,z,w,t⟩ := p
  simp only [weight,N]
  nlinarith only [sq_abs x,sq_abs y,sq_abs z,sq_abs w,
    sq_nonneg (|x|-|y|),sq_nonneg (|z|-|w|),sq_nonneg (|x|+|y|-|z|-|w|)]

theorem criterion {n : ℕ} (hs : Squarefree n) :
    Good n ↔ ∃ (j : ℕ) (p : Point), Reach 1 j p ∧ p.N=n ∧ (j+1)^2 ≤ 4*n := by
  constructor
  · intro hg
    obtain ⟨p,hq,hxy,hn⟩ := Spin.pointOfGood hg
    have hpos := hs.ne_zero
    obtain ⟨k,j,hk,h⟩ := reach (p:=p) ⟨hq,hxy,by omega⟩
    have := h.unit hk hs hn
    subst k
    refine ⟨j,p,h,hn,?_⟩
    have hu := (h.valid hk).2
    have hm : ((j:ℤ)+1)^2 ≤ 4*(n:ℤ) := by
      rw [add_comm,← hn]
      exact le_trans (by gcongr) (cauchy p)
    exact_mod_cast hm
  · rintro ⟨j,p,h,hn,_⟩
    have hv := (h.valid (by decide)).1
    exact Spin.ofPoint hv.1 hv.2.1 hn

end FourSquareRefinement.Path
#print axioms FourSquareRefinement.Path.criterion
