import ObTest6
namespace FourSquareRefinement.ExtraFilter
lemma at_five {p : ℕ} (hp : p.Prime) (h : ¬IsSquare (-5:ZMod p)) : badFive p := by
  have ht : p≠2 := by rintro rfl;exact h ⟨1,by decide⟩
  have h₅ : p%5≠0 := by
    intro hu
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hu) with h'|h'
    · omega
    subst p; exact h ⟨0,by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have hs := needed (s:=-1) ht (by norm_num;exact h)
  push_cast at hs
  rw [ZMod.exists_sq_eq_neg_one_iff] at hs
  refine ⟨ht,h₅,?_⟩
  have := five_iff p
  simp only [bne_iff_ne]
  cases he : oddFive p <;> simp [he] at this ⊢ <;> tauto

lemma at_ten {p : ℕ} (hp : p.Prime) (h : ¬IsSquare (-10:ZMod p)) : badTen p := by
  have ht : p≠2 := by rintro rfl;exact h ⟨0,by decide⟩
  have h₅ : p%5≠0 := by
    intro hu
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hu) with h'|h'
    · omega
    subst p; exact h ⟨0,by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have hs := needed (s:=-2) ht (by norm_num;exact h)
  push_cast at hs
  rw [ZMod.exists_sq_eq_neg_two_iff ht] at hs
  refine ⟨ht,h₅,?_⟩
  have hv := five_iff p
  have ho := hp.mod_two_eq_one_iff_ne_two.mpr ht
  have hh : (p%8=5 ∨ p%8=7) ↔ IsSquare (p:ZMod 5) := by rw [← hs];omega
  simp only [bne_iff_ne]
  cases he : oddFive p <;> simp [he] at hv ⊢ <;> tauto
end FourSquareRefinement.ExtraFilter
