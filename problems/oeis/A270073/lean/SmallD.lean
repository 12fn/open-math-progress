import Detect
namespace FourSquareRefinement.Cornacchia

def Basic (n : ℕ) := ∃ a b : ℤ, (n:ℤ)=a^2+b^2 ∨ (n:ℤ)=a^2+2*b^2

lemma direct {n : ℕ} (h : Basic n) : Good n := by
  obtain ⟨a,b,h|h⟩ := h
  · exact ofInt 0 a b 0 0 (by simp) (by rw [h]; ring) (by ring)
  exact ofInt b b a 0 b (mul_self_nonneg _) (by rw [h]; ring) (by ring)

lemma smallD {n : ℕ} {A B C a b : ℤ} (hA : 0<A) (hB : 2*|B| ≤ A)
    (hD : 0 < A*C-B^2) (hl : A*C-B^2 < 5) (hu : ¬3 ∣ A*C-B^2)
    (hb : 3*A^2 ≤ 4*(A*C-B^2)) (he : (n:ℤ)=F A B C a b) : Basic n := by
  have hd : A*C-B^2=1 ∨ A*C-B^2=2 ∨ A*C-B^2=4 := by omega
  have ha : A ≤ 2 := by nlinarith
  have h₁ := abs_le.mp (show |B| ≤ 1 by omega)
  have hc : (A=1 ∧ B=0 ∧ (C=1 ∨ C=2 ∨ C=4)) ∨ (A=2 ∧ B=0 ∧ C=2) := by
    obtain ⟨_,_⟩ := h₁
    rcases (show A=1 ∨ A=2 by omega) with rfl|rfl
    · have hb0 : B=0 := by have := abs_le.mp (show |B| ≤ 0 by omega); omega
      subst B; norm_num at hd; exact .inl ⟨rfl,rfl,hd⟩
    rcases (show B=0 ∨ B=1 ∨ B= -1 by omega) with rfl|rfl|rfl <;> norm_num at hd <;> omega
  unfold F at he
  rcases hc with ⟨rfl,rfl,rfl|rfl|rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨a,b,.inl (by linarith)⟩
  · exact ⟨a,b,.inr (by linarith)⟩
  · exact ⟨a,2*b,.inl (by linarith)⟩
  exact ⟨a+b,a-b,.inl (by linarith)⟩

end FourSquareRefinement.Cornacchia
