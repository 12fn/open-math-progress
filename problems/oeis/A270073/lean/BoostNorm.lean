import Base
namespace FourSquareRefinement.Boost

def coef (b : ℤ) := 1+4*b^2
def rem (b v : ℤ) := (8+48*b^2)*v^2

lemma boostCost {a b : ℤ} (ha : a^2-3*b^2=1) (k v : ℤ) :
    4*coef b*((a*k-3*b*v)^2+(a*v-b*k)^2)=(2*coef b*k-8*a*b*v)^2+4*v^2 := by
  unfold coef
  linear_combination (4*(1+4*b^2)*(k^2+v^2)-64*b^2*v^2)*ha

lemma ofBoost {n : ℕ} {a b u v M L : ℤ} (hn : (n:ℤ)=u^2+6*v^2)
    (ha : a^2-3*b^2=1) (he : M^2+coef b*L^2=coef b*u^2+rem b v)
    (hm : M^2 ≤ rem b v) (hd : 2*coef b ∣ M+8*a*b*v) : Good n := by
  obtain ⟨k,hk⟩ := hd
  have hc : 0 < coef b := by unfold coef; positivity
  have hl : u^2 ≤ L^2 := le_of_mul_le_mul_left (by linarith) hc
  have he' : M=2*coef b*k-8*a*b*v := by linarith
  have ht := boostCost ha k v
  rw [← he'] at ht
  apply Frame.ofPositiveFrame (p:=⟨u,a*k-3*b*v,a*v-b*k,k⟩) _ _ hl
  · simp only [Frame.posF]
    linear_combination -hn+(6*v^2-2*k^2)*ha
  · simp only [Frame.C]
    apply mul_left_cancel₀ hc.ne'
    unfold rem coef at *
    linear_combination ht+he-2*(1+4*b^2)*hn

end FourSquareRefinement.Boost
