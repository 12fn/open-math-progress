import SwapPair
namespace FourSquareRefinement.Boost

variable {C M U d e : ℤ}

lemma positiveSplit {C A B : ℤ} (h : C ∣ A*B) (hc : 0 < C) :
    ∃ d e : ℤ, 0 < d ∧ 0 < e ∧ C=d*e ∧ d ∣ A ∧ e ∣ B := by
  obtain ⟨d,e,hd,he,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  have hd' : d≠0 := by rintro rfl; simp at hc
  have he' : e≠0 := by rintro rfl; simp at hc
  exact ⟨|d|,|e|,abs_pos.mpr hd',abs_pos.mpr he',by rw [← abs_mul,abs_of_pos hc],
    by simpa using hd,by simpa using he⟩

lemma copart (ha : 2*d ∣ M+U) (hb : 2*e ∣ M-U) (hu : IsCoprime U (d*e)) :
    IsCoprime d e := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨p,q,h⟩ := hu
  have hU : U=d*x-e*y := by linarith
  rw [hU] at h
  exact ⟨p*x+q*e,-p*y,by linear_combination h⟩

lemma partition (hc : 0 < C) (h2 : C%4=2) (h4 : 4 ∣ M-U)
    (hs : C ∣ M^2-U^2) :
    ∃ d e : ℤ, 0 < d ∧ 0 < e ∧ C=d*e ∧ 2 ∣ e ∧ 2*d ∣ M+U ∧ 2*e ∣ M-U := by
  obtain ⟨k,hk⟩ : ∃ k, C=2*(2*k+1) := ⟨C/4,by omega⟩
  obtain ⟨A,hA⟩ : 2 ∣ M+U := by omega
  obtain ⟨B,hB⟩ := h4
  have hcop : IsCoprime (2*k+1) (2:ℤ) := ⟨1,-k,by ring⟩
  have hdiv : 2*k+1 ∣ A*B := by
    apply (hcop.pow_right (n:=3)).dvd_of_dvd_mul_left
    rw [show (2:ℤ)^3*(A*B)=M^2-U^2 by rw [sq_sub_sq,hA,hB]; ring]
    exact dvd_trans (by rw [hk]; exact dvd_mul_left _ _) hs
  obtain ⟨d,e,hd,he,hde,⟨x,hx⟩,⟨y,hy⟩⟩ := positiveSplit hdiv (by omega)
  exact ⟨d,2*e,hd,by omega,by rw [hk,hde]; ring,dvd_mul_right _ _,
    ⟨x,by rw [hA,hx]; ring⟩,⟨y,by rw [hB,hy]; ring⟩⟩

end FourSquareRefinement.Boost
