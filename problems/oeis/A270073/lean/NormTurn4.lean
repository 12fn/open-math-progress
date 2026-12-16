import NormMean4
namespace FourSquareRefinement.Norm22
variable {x y a b u v : ℤ} {n : ℕ}

lemma balancedProduct (hn : (n:ℤ)=F a b*F x y) (hb : balanced a b) (hd : 7 ∣ b)
    (hr : 7 ∣ x-2*y) : Good n := by
  obtain ⟨t,ht,hs⟩ := chooseSector hb x y
  have ht' : F a b=F a t ∧ 7 ∣ t := by
    rcases ht with rfl|rfl
    · exact ⟨rfl,hd⟩
    exact ⟨(negRight _ _).symm,dvd_neg.mpr hd⟩
  rw [ht'.1,product] at hn
  apply good hn _ hs
  obtain ⟨i,hi⟩ := ht'.2
  obtain ⟨j,hj⟩ := hr
  exact ⟨a*j-i*(22*y+2*x),by linear_combination a*hj-(22*y+2*x)*hi⟩

def direction (x y : ℤ) := 7 ∣ x-2*y ∨ 7 ∣ x+2*y

lemma signProduct (hn : (n:ℤ)=F a b*F x y) (hb : balanced a b) (hd : 7 ∣ b)
    (hr : direction x y) : Good n := by
  rcases hr with h|h
  · exact balancedProduct hn hb hd h
  rw [← negRight x y] at hn
  exact balancedProduct hn hb hd (by omega)

lemma turnField (x y : ZMod 7) (hn : ¬IsSquare (x^2+22*y^2)) :
    (x-y=2*(x+y) ∨ x-y= -2*(x+y)) ∨ (x+y=2*(y-x) ∨ x+y= -2*(y-x)) := by
  have h : ∀ x y : ZMod 7, ¬(∃ z : ZMod 7, x^2+22*y^2=z*z) →
      (x-y=2*(x+y) ∨ x-y= -2*(x+y)) ∨ (x+y=2*(y-x) ∨ x+y= -2*(y-x)) := by decide
  exact h _ _ hn

lemma dirField (u v : ℤ) :
    direction u v ↔ (u:ZMod 7)=2*v ∨ (u:ZMod 7)= -2*v := by
  have h₁ := ZMod.intCast_zmod_eq_zero_iff_dvd (u-2*v) 7
  have h₂ := ZMod.intCast_zmod_eq_zero_iff_dvd (u+2*v) 7
  push_cast at h₁ h₂
  unfold direction
  rw [← h₁,← h₂,sub_eq_zero,add_eq_zero_iff_eq_neg,neg_mul]


end FourSquareRefinement.Norm22
