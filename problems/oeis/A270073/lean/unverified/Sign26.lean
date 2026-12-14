import Pre26
namespace FourSquareRefinement.TwentySix

def I (x y : ℤ) := x^2+26*y^2
def H (x y : ℤ) := 3*x^2+2*x*y+9*y^2
def J (x y : ℤ) := 2*x^2+13*y^2
def K (x y : ℤ) := 5*x^2+4*x*y+6*y^2

def Balanced (a b : ℤ) := 16*b^2 ≤ a^2 ∧ 4*a^2 ≤ 169*b^2

lemma signJ {a b : ℤ} (h : Balanced a b) (x y : ℤ) :
    ∃ t : ℤ, t^2=b^2 ∧ 4*(a*y+2*t*x)^2 ≤ (a*x-13*t*y)^2 := by
  have h₁ := mul_le_mul_of_nonneg_right h.1 (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right h.2 (sq_nonneg y)
  rcases le_or_gt (4*(a*y+2*b*x)^2) ((a*x-13*b*y)^2) with hp|hp
  · exact ⟨b,rfl,hp⟩
  exact ⟨-b,neg_sq _,by linarith⟩

lemma signK {a b : ℤ} (h : Balanced a b) (x y : ℤ) :
    ∃ t : ℤ, t^2=b^2 ∧ (a*x-t*(2*x+6*y))*(a*y+t*(5*x+2*y)) ≤ 0 := by
  have hm : (a^2-34*b^2)*(x*y) ≤ 9*b^2*(x^2+y^2) := by
    rcases le_total 0 (x*y) with hp|hp
    · have hu : a^2-34*b^2 ≤ 18*b^2 := by linarith [h.2,sq_nonneg b]
      linarith [mul_le_mul_of_nonneg_right hu hp,mul_nonneg (sq_nonneg b) (sq_nonneg (x-y))]
    · have hl : -(18*b^2) ≤ a^2-34*b^2 := by linarith [h.1]
      linarith [mul_le_mul_of_nonpos_right hl hp,mul_nonneg (sq_nonneg b) (sq_nonneg (x+y))]
  rcases le_or_gt ((a*x-b*(2*x+6*y))*(a*y+b*(5*x+2*y))) 0 with hp|hp
  · exact ⟨b,rfl,hp⟩
  exact ⟨-b,neg_sq _,by linarith [sq_nonneg (b*x),sq_nonneg (b*y)]⟩

end FourSquareRefinement.TwentySix
