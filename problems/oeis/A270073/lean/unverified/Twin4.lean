import FullR3
namespace FourSquareRefinement.Twin
variable {n : ℕ} {L b Y Z t W : ℤ}

def sector (L b Y t W : ℤ) :=
  (W^2+(Y-2*b)^2+t^2=L ∧ 0≤b*(Y-b)) ∨
  (W^2+3*Y^2+t^2=L+2*b^2 ∧ Y^2≤b^2)

def hit (n : ℕ) (b Y Z t W : ℤ) :=
  Y^2+Z^2=(n:ℤ)-3*b^2+t^2 ∧ sector ((n:ℤ)-3*b^2) b Y t W

lemma halve (h : hit n b Y Z t W) : ∃ z w : ℤ, Z=z+w ∧ W=z-w := by
  obtain ⟨h1,h2⟩ := h
  have hd : 2 ∣ Z^2-W^2 := by
    rcases h2 with ⟨he,_⟩|⟨he,_⟩
    · exact ⟨t^2-2*b*(Y-b),by linear_combination h1-he⟩
    exact ⟨t^2+Y^2-b^2,by linear_combination h1-he⟩
  have hz := Boost.paritySquare Z
  have hw := Boost.paritySquare W
  obtain ⟨z,hz⟩ : 2 ∣ Z+W := by omega
  obtain ⟨w,hw⟩ : 2 ∣ Z-W := by omega
  exact ⟨z,w,by omega,by omega⟩

lemma good (h : hit n b Y Z t W) : Good n := by
  obtain ⟨z,w,rfl,rfl⟩ := halve h
  obtain ⟨h1,h2⟩ := h
  rcases h2 with ⟨he,hp⟩|⟨he,hp⟩
  · exact ofInt (Y-b) (2*b) z w t (by linarith) (by linarith) (by linarith)
  exact ofInt (b+Y) (b-Y) z w t (by linarith) (by linarith) (by linarith)

end FourSquareRefinement.Twin
