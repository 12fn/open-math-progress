import CircMin4
namespace FourSquareRefinement.Circle
open Quaternion Rotor
variable {n p m : ℕ} {w t : ℍ[ℤ]} {s : ℤ}

lemma cancel_square (hs : s≠0) (z : ℤ) : IsSquare (s^2*z) ↔ IsSquare z := by
  constructor
  · rintro ⟨t,ht⟩
    rw [← sq] at ht
    obtain ⟨u,rfl⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp
      (show s^2 ∣ t^2 from ⟨_,ht.symm⟩)
    rw [mul_pow] at ht
    exact ⟨u,by rw [← sq]; exact mul_left_cancel₀ (pow_ne_zero 2 hs) ht⟩
  exact fun h => (IsSquare.sq s).mul h

lemma pair_scale (hs : s≠0) (x y : ℤ) :
    pairOK (s^2*x) (s^2*y) ↔ pairOK x y := by
  unfold pairOK
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm (2:ℤ),← mul_add,
    ← mul_sub,cancel_square hs,cancel_square hs]

lemma hit_scale (hs : s≠0) (w : ℍ[ℤ]) : hit (s • w) ↔ hit w := by
  have he (x y : ℤ) : s*x*(s*y)=s^2*(x*y) := by ring
  simp only [hit,okay,re_smul,imI_smul,imJ_smul,imK_smul,smul_eq_mul,he,pair_scale hs]


end FourSquareRefinement.Circle
