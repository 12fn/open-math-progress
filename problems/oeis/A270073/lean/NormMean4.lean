import NormBase4
namespace FourSquareRefinement.Norm22
variable {x y a b u v : ℤ} {n : ℕ}

def balanced (a b : ℤ) := 18*b^2≤a^2 ∧ a^2≤27*b^2
def A (a b : ℤ) := 62*b^2-2*a^2
def B (a b : ℤ) := -27*(a^2-22*b^2)
def C (a b : ℤ) := 62*a^2-968*b^2

lemma mean (a b x y : ℤ) :
    S (a*x-22*b*y) (a*y+b*x)+S (a*x-22*(-b)*y) (a*y+(-b)*x)=
      2*(A a b*x^2+B a b*x*y+C a b*y^2) := by
  unfold S A B C; ring

lemma disc (hb : balanced a b) : B a b^2≤4*A a b*C a b := by
  obtain ⟨h1,h2⟩ := hb
  have h3 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have h4 := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr h1)
  have h5 := mul_nonneg (sq_nonneg b) (sub_nonneg.mpr h2)
  unfold A B C
  linarith only [h3,h4,h5]

lemma positiveMean (hb : balanced a b) (x y : ℤ) :
    0≤A a b*x^2+B a b*x*y+C a b*y^2 := by
  by_cases hz : b=0
  · have ha : a=0 := by nlinarith [hb.2]
    simp [A,B,C,ha,hz]
  have hp : 0<A a b := by unfold A; nlinarith [hb.2,sq_pos_of_ne_zero hz]
  apply nonneg_of_mul_nonneg_right _ (show 0<4*A a b by positivity)
  have he := mul_nonneg (sub_nonneg.mpr (disc hb)) (sq_nonneg y)
  linarith only [he,sq_nonneg (2*A a b*x+B a b*y)]

lemma chooseSector (hb : balanced a b) (x y : ℤ) :
    ∃ t : ℤ, (t=b ∨ t= -b) ∧ 0≤S (a*x-22*t*y) (a*y+t*x) := by
  rcases le_or_gt 0 (S (a*x-22*b*y) (a*y+b*x)) with h|h
  · exact ⟨b,.inl rfl,h⟩
  exact ⟨-b,.inr rfl,by linarith only [h,mean a b x y,positiveMean hb x y]⟩


end FourSquareRefinement.Norm22
