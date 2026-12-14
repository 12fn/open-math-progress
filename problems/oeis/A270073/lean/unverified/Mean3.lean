import NormPair3
namespace FourSquareRefinement.Blade
variable {a b x y : ℤ} {d e D H : ℕ}

lemma meanBounds (hx : x^2+D*y^2=4*(e:ℤ)) (a b : ℤ) :
    4*min (a^2) (D*b^2)*(e:ℤ) ≤ a^2*x^2+(D*b^2)*(D*y^2) ∧
    a^2*x^2+(D*b^2)*(D*y^2) ≤ 4*max (a^2) (D*b^2)*(e:ℤ) := by
  have h1 := sq_nonneg x
  have h2 : 0 ≤ (D:ℤ)*y^2 := by positivity
  constructor
  · rw [mul_right_comm 4,← hx,mul_comm]
    linear_combination mul_le_mul_of_nonneg_right (min_le_left (a^2) (D*b^2)) h1 +
      mul_le_mul_of_nonneg_right (min_le_right (a^2) (D*b^2)) h2
  rw [mul_right_comm 4,← hx]
  linear_combination mul_le_mul_of_nonneg_right (le_max_left (a^2) (D*b^2)) h1 +
    mul_le_mul_of_nonneg_right (le_max_right (a^2) (D*b^2)) h2

theorem bothBounds (hD : simpleD D) (hh : H%2=1) (hr : RNorm D H)
    (he : H=d*e) (ha : a^2+D*b^2=4*(d:ℤ)) :
    (∃ M l : ℤ, M^2+D*l^2=4*(H:ℤ) ∧ M^2 ≤ max (a^2) (D*b^2)*e) ∧
    (∃ M l : ℤ, M^2+D*l^2=4*(H:ℤ) ∧ min (a^2) (D*b^2)*e ≤ M^2) := by
  obtain ⟨x,y,hx⟩ := complementRep hD hh hr he ha
  have hc : (D:ℤ)%2=1 := by unfold simpleD at hD; omega
  obtain ⟨M,l,hM,_,h⟩ := pairSigns hc ha hx
  obtain ⟨N,j,hN,_,g⟩ := pairSigns (x:=x) (e:=e) (y:=-y) hc ha (by rwa [neg_sq])
  have hu : 2*(M^2+N^2)=a^2*x^2+(D*b^2)*(D*y^2) := by
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    rw [show 2*(2*(M^2+N^2))=(2*M)^2+(2*N)^2 by ring,hM,hN]
    ring
  rw [he,Nat.cast_mul,← mul_assoc]
  obtain ⟨h₁,h₂⟩ := meanBounds hx a b
  rw [← hu] at h₁ h₂
  rcases le_total (M^2) (N^2) with hl|hl
  · exact ⟨⟨M,l,h,by linarith⟩,N,j,g,by linarith⟩
  exact ⟨⟨N,j,g,by linarith⟩,M,l,h,by linarith⟩

end FourSquareRefinement.Blade
