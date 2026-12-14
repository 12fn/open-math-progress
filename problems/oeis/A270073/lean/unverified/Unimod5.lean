import RoundII5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma extend (h : f.Produces g v) {a b i j : ℤ} (he : i*a+j*b=1) :
    (f.addMul g a b).Produces (f.addMul g (-j) i) v := by
  obtain ⟨ho,hx,hy,hz,hw,ht⟩ := h
  simp only [Produces,addMul,← hx,← hy,← hz,← hw,← ht,omegaPair,X,Y,Z,W,T]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold omegaPair at ho;linear_combination (i*a+j*b)*ho
  · linear_combination (f.b*g.c-f.c*g.b)*he
  · linear_combination (f.a*g.d-f.d*g.a)*he
  · linear_combination (f.c*g.a-f.a*g.c)*he
  · linear_combination (f.b*g.d-f.d*g.b)*he
  linear_combination (f.c*g.d-f.d*g.c)*he

lemma mix (h : f.Produces g v) (r i j : ℤ) :
    ∃ a b : ℤ, r ∣ a-1 ∧ r ∣ b ∧
      (f.addMul g a b).a=f.a+r*v.z*i ∧ (f.addMul g a b).c=f.c+r*v.z*j := by
  refine ⟨1+r*(-g.c*i+g.a*j),r*(f.c*i-f.a*j),⟨-g.c*i+g.a*j,by ring⟩,
    dvd_mul_right _ _,?_⟩
  rw [← h.2.2.2.1]
  simp only [addMul,Z]
  constructor <;> ring

end FourSquareRefinement.Avoid
