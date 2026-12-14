import OrbitDiv
namespace FourSquareRefinement.Boost

variable {a b r s M L : ℤ} {n : ℕ}

lemma shiftRes (ha : a^2-3*b^2=1) (he : M^2+det b*L^2=rhs a b r s) :
    det b ∣ M^2-res a b r s^2 := by
  have h := negCost ha 0 r s
  simp only [mul_zero,zero_add] at h
  exact ⟨-L^2-((r+2*0)^2+4*(a*s+b*(r+0))^2+4*(3*b*s+a*(r+0))^2-2*(6*s^2-r^2)),
    by linear_combination he+h⟩

lemma negAim (hn : (n:ℤ)=6*s^2-r^2) (ha : a^2-3*b^2=1)
    (he : M^2+det b*L^2=rhs a b r s)
    (hf : (det b+1)*rhs a b r s ≤ shift a b r s^2)
    (h : Aim (det b) M L (res a b r s)) : Good n := by
  obtain ⟨X,Y,hx,h₂⟩ := h
  have hu := hx.symm.trans he
  exact negLift hn ha hu h₂ (shiftBound (detPos b) hu hf)

theorem negDivisor (hn : (n:ℤ)=6*s^2-r^2) (ha : a^2-3*b^2=1)
    (he : M^2+det b*L^2=rhs a b r s) (hm : M%2=1)
    (hu : IsCoprime (res a b r s) (det b))
    (hf : (det b+1)*rhs a b r s ≤ shift a b r s^2) :
    ∃ d e : ℤ, 0 < d ∧ 0 < e ∧ det b=d*e ∧ 2 ∣ e ∧ IsCoprime d e ∧
      (2*d ∣ M+res a b r s ∧ 2*e ∣ M-res a b r s ∨
       2*d ∣ M-res a b r s ∧ 2*e ∣ M+res a b r s) ∧
      (ShortDiv d e M L → Good n) := by
  obtain ⟨d,e,hd,he',hc,h₂,hcop,hpm,h⟩ := aimTest (L:=L) (detPos b)
    (by unfold det; omega) hm hu (shiftRes ha he)
  exact ⟨d,e,hd,he',hc,h₂,hcop,hpm,fun hs => negAim hn ha he hf (h.mpr hs)⟩

end FourSquareRefinement.Boost
#print axioms FourSquareRefinement.Boost.negDivisor
