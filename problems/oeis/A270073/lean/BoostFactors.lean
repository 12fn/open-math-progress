import BoostPrime
namespace FourSquareRefinement.Boost

theorem fiveFactors {n : ℕ} {u v r s x y : ℤ} (hn : (n:ℤ)=u^2+6*v^2)
    (he : (r^2+5*s^2)*(x^2+5*y^2)=5*u^2+56*v^2)
    (hm : max (r^2) (5*s^2)*(x^2+5*y^2) ≤ 56*v^2) (h₂ : 2 ∣ r*x-5*s*y) :
    Good n := by
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left (r^2) (5*s^2)) (sq_nonneg x)
  have h₃ := mul_le_mul_of_nonneg_right (le_max_right (r^2) (5*s^2))
    (show 0 ≤ 5*y^2 by positivity)
  rcases le_or_gt ((r*x-5*s*y)^2) (56*v^2) with h|h
  · exact five (L:=r*y+s*x) hn (by linear_combination he) h h₂
  apply five (L:=r*y-s*x) (M:=r*x+5*s*y) hn (by linear_combination he)
  · linarith only [h,h₁,h₃,hm]
  obtain ⟨k,hk⟩ := h₂
  exact ⟨k+5*s*y,by linarith⟩

end FourSquareRefinement.Boost
#print axioms FourSquareRefinement.Boost.fiveFactors
