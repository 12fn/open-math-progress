import PathIff
namespace FourSquareRefinement.Boost

def det (b : ℤ) := 2+4*b^2
def res (a b r s : ℤ) := (2*det b-1)*r+8*a*b*s
def shift (a b r s : ℤ) := res a b r s-det b*r
def rhs (a b r s : ℤ) := 16*s^2-16*a*b*r*s+(1-3*det b)*r^2

lemma detPos (b : ℤ) : 0 < det b := by unfold det; positivity

lemma negCost {a b : ℤ} (ha : a^2-3*b^2=1) (k r s : ℤ) :
    det b*((r+2*k)^2+4*(a*s+b*(r+k))^2+4*(3*b*s+a*(r+k))^2-2*(6*s^2-r^2)) =
    (2*det b*k+res a b r s)^2-rhs a b r s := by
  unfold rhs res det
  linear_combination (4*(2+4*b^2)*(s^2+(r+k)^2)-64*b^2*s^2)*ha

lemma negLift {n : ℕ} {a b r s M L : ℤ} (hn : (n:ℤ)=6*s^2-r^2)
    (ha : a^2-3*b^2=1) (he : M^2+det b*L^2=rhs a b r s)
    (hd : 2*det b ∣ M-res a b r s)
    (hs : det b^2*L^2 ≤ (M-shift a b r s)^2) : Good n := by
  obtain ⟨k,hk⟩ := hd
  have hm : M=2*det b*k+res a b r s := by linarith
  have hc := detPos b
  have hl : L^2 ≤ (r+2*k)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
    apply hs.trans
    rw [hm,shift,← mul_pow]
    apply le_of_eq
    ring
  have hc' := negCost ha k r s
  rw [← hm] at hc'
  apply Frame.ofFrame (p:=⟨r+2*k,a*s+b*(r+k),3*b*s+a*(r+k),k⟩) _ _ hl
  · simp only [Frame.F]
    linear_combination -hn+(6*s^2-2*(r+k)^2)*ha
  · simp only [Frame.C]
    apply mul_left_cancel₀ hc.ne'
    linear_combination hc'+he-2*det b*hn

lemma shiftBound {C M L H F : ℤ} (hc : 0 < C) (he : M^2+C*L^2=H)
    (hf : (C+1)*H ≤ F^2) : C^2*L^2 ≤ (M-F)^2 := by
  subst H
  apply le_of_mul_le_mul_left _ (show 0 < C+1 by omega)
  linear_combination C*hf+sq_nonneg ((C+1)*M-F)

end FourSquareRefinement.Boost
