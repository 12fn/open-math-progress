import Direction5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}

def D (a b : ℤ) := 5*(a^4+b^4)+4*a^2*b^2

lemma select_sign (x y : ℤ) (h : (5:ℤ) ∣ x^2-y^2) :
    ∃ s : ℤ, s^2=x^2 ∧ 5 ∣ s-y := by
  have hp : Prime (5:ℤ) := by norm_num
  rw [sq_sub_sq] at h
  rcases hp.dvd_mul.mp h with he|he
  · first | exact ⟨x,rfl,he⟩ | exact ⟨-x,neg_sq _,by rw [show -x-y= -(x+y) by ring]; exact dvd_neg.mpr he⟩
  first | exact ⟨x,rfl,he⟩ | exact ⟨-x,neg_sq _,by rw [show -x-y= -(x+y) by ring]; exact dvd_neg.mpr he⟩

lemma five (a b u M : ℤ) (hn : 5*(n:ℤ)=M^2+D a b*u^2) :
    Good n := by
  have hd : 5 ∣ M^2-(a*b*u)^2 := by
    refine ⟨(n:ℤ)-(a^4+b^4+a^2*b^2)*u^2,?_⟩
    unfold D at hn
    linear_combination -hn
  obtain ⟨s,hs,k,hk⟩ := select_sign _ _ hd
  let R := k+a*b*u
  have he : s=5*R-4*a*b*u := by unfold R;linarith
  refine ofInt (b^2*u) (a^2*u) (2*(R-a*b*u)) R (2*R-a*b*u) ?_ ?_ (by ring)
  · rw [show b^2*u*(a^2*u)=(a*b*u)^2 by ring]; positivity
  rw [← hs,he] at hn
  unfold D at hn
  apply mul_left_cancel₀ (by decide : (5:ℤ)≠0)
  linear_combination hn

end FourSquareRefinement.Sector
