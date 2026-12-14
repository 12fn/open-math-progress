import Partition3
namespace FourSquareRefinement.Boost

variable {C M L U d e : ℤ}

def Aim (C M L U : ℤ) :=
  ∃ X Y : ℤ, M^2+C*L^2=X^2+C*Y^2 ∧ 2*C ∣ X-U

lemma aimNeg : Aim C M L (-U) ↔ Aim C M L U := by
  constructor
  · rintro ⟨X,Y,h,hx⟩
    exact ⟨-X,Y,by rw [neg_sq,← h],by rw [show -X-U= -(X- -U) by ring]; exact dvd_neg.mpr hx⟩
  rintro ⟨X,Y,h,hx⟩
  exact ⟨-X,Y,by rw [neg_sq,← h],by rw [show -X- -U= -(X-U) by ring]; exact dvd_neg.mpr hx⟩

theorem orientedTest (hd : 0 < d) (he : 0 < e) (hm : M%2=1) (h₂ : 2 ∣ e)
    (ha : 2*d ∣ M+U) (hb : 2*e ∣ M-U) (hc : IsCoprime d e) :
    Aim (d*e) M L U ↔ ShortDiv d e M L := by
  rw [← pairIff hd he (by omega : M≠0)]
  refine ⟨?_,fun hp => flipOfPair hp ha hb hc⟩
  rintro ⟨X,Y,h,hx⟩
  have h1 : 2*d ∣ X-U := dvd_trans (by rw [← mul_assoc]; exact dvd_mul_right _ _) hx
  have h2 : 2*e ∣ X-U := dvd_trans (by rw [mul_comm d,← mul_assoc]; exact dvd_mul_right _ _) hx
  exact pairOfFlip hd he hm h₂ h (by rw [show M+X=M+U+(X-U) by ring]; exact dvd_add ha h1)
    (by rw [show M-X=M-U-(X-U) by ring]; exact dvd_sub hb h2)

theorem aimTest (hc : 0 < C) (h2 : C%4=2) (hm : M%2=1) (hu : IsCoprime U C)
    (hs : C ∣ M^2-U^2) :
    ∃ d e : ℤ, 0 < d ∧ 0 < e ∧ C=d*e ∧ 2 ∣ e ∧ IsCoprime d e ∧
      (2*d ∣ M+U ∧ 2*e ∣ M-U ∨ 2*d ∣ M-U ∧ 2*e ∣ M+U) ∧
      (Aim C M L U ↔ ShortDiv d e M L) := by
  have hu' : U%2=1 := by
    by_contra hf
    obtain ⟨p,q,h⟩ := hu
    have h1 := dvd_mul_of_dvd_right (by omega : 2 ∣ U) p
    have h2 := dvd_mul_of_dvd_right (by omega : 2 ∣ C) q
    omega
  by_cases h4 : 4 ∣ M-U
  · obtain ⟨d,e,hd,he,rfl,h₂,ha,hb⟩ := partition hc h2 h4 hs
    have h := copart ha hb hu
    exact ⟨d,e,hd,he,rfl,h₂,h,.inl ⟨ha,hb⟩,orientedTest hd he hm h₂ ha hb h⟩
  obtain ⟨d,e,hd,he,rfl,h₂,ha,hb⟩ := partition (U:=-U) (M:=M) hc h2 (by omega)
    (by rwa [neg_sq])
  have h := copart ha hb hu.neg_left
  exact ⟨d,e,hd,he,rfl,h₂,h,.inr ⟨by simpa [sub_eq_add_neg] using ha,by simpa using hb⟩,
    aimNeg.symm.trans (orientedTest hd he hm h₂ ha hb h)⟩

end FourSquareRefinement.Boost
