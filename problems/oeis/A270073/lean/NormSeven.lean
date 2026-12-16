import Qseven
namespace FourSquareRefinement.Seven

lemma inert {q : ℕ} (hq : q.Prime) (hn : ¬IsSquare (q:ZMod 7)) :
    q≠2 ∧ q≠7 ∧ ¬IsSquare (-7:ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have h₂ : q≠2 := fun he => hn (by subst q; exact ⟨3,by decide⟩)
  have h₇ : q≠7 := fun he => hn (by subst q; exact ⟨(0:ZMod 7),by rw [ZMod.natCast_self,zero_mul]⟩)
  exact ⟨h₂,h₇,mt (reciprocity h₂ h₇).mp hn⟩

lemma inertDvd {q : ℕ} (hq : q.Prime) (hn : ¬IsSquare (q:ZMod 7)) {b v : ℤ}
    (hd : (q:ℤ) ∣ b^2+7*v^2) : (q:ℤ) ∣ b ∧ (q:ℤ) ∣ v := by
  have : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  push_cast at hd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hv : (v:ZMod q)=0 := by
    by_contra h
    apply (inert hq hn).2.2
    refine ⟨(b:ZMod q)/v,?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero 2 h)]
    linear_combination -hd
  rw [hv] at hd
  simp at hd
  exact ⟨hd,hv⟩

def Clean (u t b v : ℤ) :=
  ∀ q : ℕ, q.Prime → ¬IsSquare (q:ZMod 7) →
    (q:ℤ) ∣ u → (q:ℤ) ∣ t → (q:ℤ) ∣ b → (q:ℤ) ∣ v → False

lemma normSquare (u t b v : ℤ) (hu : 0 ≤ u) (he : u*t=b^2+7*v^2) (hc : Clean u t b v) :
    IsSquare (u:ZMod 7) := by
  by_contra h
  have hp : 0 < u := by
    by_contra! he
    have hu0 : u=0 := by omega
    exact h ⟨0,by simp [hu0]⟩
  obtain ⟨q,hq,hd,hn⟩ := factor (m:=u.natAbs) (by rwa [← Int.cast_natCast,
    Int.natAbs_of_nonneg hu])
  have hd' : (q:ℤ) ∣ u := Int.natCast_dvd.mpr hd
  obtain ⟨hb,hv⟩ := inertDvd hq hn (b:=b) (v:=v) (he ▸ dvd_mul_of_dvd_left hd' t)
  have hnt : ¬(q:ℤ) ∣ t := fun ht => hc q hq hn hd' ht hb hv
  obtain ⟨B,hB⟩ := hb
  obtain ⟨V,hV⟩ := hv
  have h₁ : u*t=(q:ℤ)^2*(B^2+7*V^2) := by rw [he,hB,hV]; ring
  have h₂ : (q:ℤ)^2 ∣ u := by
    apply (Nat.prime_iff_prime_int.mp hq).pow_dvd_of_dvd_mul_right
    · exact hnt
    · exact ⟨_,h₁⟩
  obtain ⟨U,hU⟩ := h₂
  have hq' : 2 ≤ (q:ℤ) := by exact_mod_cast hq.two_le
  have hU' : 0 < U := pos_of_mul_pos_right (hU ▸ hp) (sq_nonneg _)
  have hl : U < u := by
    have hq2 : (2:ℤ) ≤ (q:ℤ)^2 := by nlinarith
    nlinarith
  have h₃ : U*t=B^2+7*V^2 := by
    apply mul_left_cancel₀ (show (q:ℤ)^2 ≠ 0 by positivity)
    rw [← h₁,← mul_assoc,← hU]
  have h₄ : Clean U t B V := by
    intro r hr hn' h₁ h₂ h₃ h₄
    apply hc r hr hn' _ h₂
    · rw [hB]; exact dvd_mul_of_dvd_right h₃ _
    · rw [hV]; exact dvd_mul_of_dvd_right h₄ _
    · rw [hU]; exact dvd_mul_of_dvd_right h₁ _
  have hs := normSquare U t B V hU'.le h₃ h₄
  apply h
  rw [hU]
  push_cast
  exact (IsSquare.sq (q:ZMod 7)).mul hs
termination_by u.toNat
decreasing_by omega

end FourSquareRefinement.Seven
