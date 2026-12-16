import JumpDrop6
namespace FourSquareRefinement.Nearest
open River
variable {n : ℕ} {x y a b c D j L R u : ℤ} {s t : State}

lemma coeff (ha : 0<s.A) (hj : 2*|(drop s j).B|≤ s.A) : |j|≤|s.B| := by
  have he : |j| *s.A≤|s.B|+|(drop s j).B| := by
    rw [← abs_of_pos ha,← abs_mul]
    have ht : j*s.A=s.B-(drop s j).B := by simp [drop]
    rw [ht]
    exact abs_sub _ _
  by_contra! ho
  have hl := mul_le_mul_of_nonneg_right (show |s.B|+1≤|j| by omega) ha.le
  nlinarith only [hl,he,hj,show 1≤ s.A by omega,abs_nonneg s.B]

def cap (s : State) (M : ℤ) := |s.A|≤M ∧ |s.B|≤M

lemma cap_push {M : ℤ} (h : cap s M) (ha : 0<s.A)
    (hj : 2*|(drop s j).B|≤ s.A) (ht : 0<(drop s j).A)
    (hd : 4*(drop s j).A<s.A) : cap (drop s j) M := by
  have hh := h.1
  rw [abs_of_pos ha] at hh
  unfold cap
  rw [abs_of_pos ht]
  omega

end FourSquareRefinement.Nearest
