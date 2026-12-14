import ShortRotation3
namespace FourSquareRefinement.Pencil
variable {a b X Z t W c h k M : ℤ} {n : ℕ}

def mirror (a b X Z t W : ℤ) :=
  X^2+Z^2=t^2+a^2 ∧ 3*X^2+W^2+t^2=a^2+2*b^2 ∧ X^2≤b^2

lemma mirrorGood (hn : (n:ℤ)=a^2+3*b^2) (hm : mirror a b X Z t W) : Good n := by
  obtain ⟨h1,h2,h3⟩ := hm
  have hZ := Boost.paritySquare Z
  have hW := Boost.paritySquare W
  have he : Z^2-W^2=2*(t^2+X^2-b^2) := by linear_combination h1-h2
  obtain ⟨z,hz⟩ : 2 ∣ Z+W := by omega
  obtain ⟨w,hw⟩ : 2 ∣ Z-W := by omega
  simp only [show Z=z+w by omega,show W=z-w by omega] at h1 h2 he
  exact ofInt (b+X) (b-X) z w t (by linarith) (by linarith) (by linarith)

def md (c k : ℤ) := k^2+3*c^2

def mirrorTest (a b c h k M W : ℤ) :=
  M^2+md c k*W^2=md c k*(a^2+2*b^2)-3*h^2*a^2 ∧
  md c k ∣ k*M+3*c*h*a ∧ md c k ∣ c*M-k*h*a ∧
  (c*M-k*h*a)^2 ≤ md c k^2*b^2

lemma mirrorFrom (hpy : c^2+h^2=k^2) (hk : k≠0)
    (hc : IsCoprime c k) (he : mirrorTest a b c h k M W) :
    ∃ X Z t, mirror a b X Z t W := by
  obtain ⟨he,⟨t,ht⟩,⟨X,hx⟩,hb⟩ := he
  have hd : 0 < md c k := by unfold md; positivity
  have hu : c*t-k*X=h*a := by
    apply mul_left_cancel₀ hd.ne'
    unfold md at *
    linear_combination -c*ht+k*hx
  have hm : M=k*t+3*c*X := by
    apply mul_left_cancel₀ hd.ne'
    unfold md at *
    linear_combination k*ht+3*c*hx
  obtain ⟨Z,hz⟩ := rotateSum (a:=a) (b:=0) (X:=X) (t:=t) hpy hk hc (by simpa [shift] using hu)
  refine ⟨X,Z,t,by simpa using hz,?_,?_⟩
  · rw [hm,show 3*h^2*a^2=3*(h*a)^2 by ring,← hu] at he
    apply mul_left_cancel₀ hd.ne'
    unfold md at *
    linear_combination he
  rw [hx,mul_pow] at hb
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hd)).mp hb

end FourSquareRefinement.Pencil
