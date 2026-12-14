import RichLinks
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}

lemma late_record (f : ℝ → ℕ) (k : ℝ) (hk : 1 ≤ k)
    (hfin : ∀ H, ∃ M, ∀ J ≤ H, f J ≤ M) (M : ℝ) :
    ∃ H ≥ M, ∀ J ≤ H, H ≤ k*J → f J ≤ f H := by
  by_cases hb : ∃ m, ∀ x, f x ≤ m
  · let S := {z : ℕ | ∃ t : ℝ, ∀ x ≥ t, f x ≤ z}
    obtain ⟨m,hm⟩ := hb
    have hs : S.Nonempty := ⟨m,0,fun x _ => hm x⟩
    obtain ⟨t,ht⟩ := Nat.sInf_mem hs
    have hex : ∃ H ≥ max M (k*t), sInf S ≤ f H := by
      by_contra! he
      have hpos := he _ le_rfl
      have hmem : sInf S - 1 ∈ S := ⟨_,fun x hx => Nat.le_pred_of_lt (he x hx)⟩
      have := Nat.sInf_le hmem
      omega
    obtain ⟨H,hH,hg⟩ := hex
    obtain ⟨hl,hu⟩ := max_le_iff.mp hH
    exact ⟨H,hl,fun J _ hj => (ht J (le_of_mul_le_mul_left (hu.trans hj) (by linarith))).trans hg⟩
  push Not at hb
  obtain ⟨m,hm⟩ := hfin M
  obtain ⟨x,hx⟩ := hb m
  obtain ⟨N,hN⟩ := hfin x
  let S := {v | ∃ J ≤ x, f J = v}
  have hs : S.Nonempty := ⟨_,x,le_rfl,rfl⟩
  have hu : BddAbove S := ⟨N,by rintro _ ⟨J,hj,rfl⟩; exact hN J hj⟩
  obtain ⟨H,hh,he⟩ := Nat.sSup_mem hs hu
  have hmax (J : ℝ) (hj : J ≤ x) : f J ≤ f H :=
    (le_csSup hu (show f J ∈ S from ⟨J,hj,rfl⟩)).trans_eq he.symm
  exact ⟨H,le_of_not_ge fun h => hx.not_ge ((hmax x le_rfl).trans (hm _ h)),
    fun J hj _ => hmax J (hj.trans hh)⟩

lemma cap_late_record (hnp : ¬Perm) (hr : Regime l B) (M : ℝ) :
    ∃ H ≥ M, ∀ J ≤ H, H ≤ 2*(l:ℝ)^2*J → capCount J ≤ capCount H := by
  have hl : (2:ℝ) ≤ l := by exact_mod_cast hr.1
  apply late_record capCount _ (by nlinarith) _ M
  intro H
  exact ⟨_,fun J hj => cap_uniform hnp hr (le_max_left (lg B) H)
    (hj.trans (le_max_right _ H))⟩

#print axioms cap_late_record

structure Site (l M : ℕ) (H R : ℝ) (i : ℕ) : Prop where
  crossing : ∃ J, CapUp J i ∧ J ≤ H
  index : 4 ≤ i
  peaks : ∀ p : ℕ, p.Prime → p ∣ a i →
    M^(2*l^3) < p ∧ R < lg p ∧ H < (l:ℝ)^2*lg p ∧ lg p ≤ H ∧ a (i+1) ≤ p^l

def SeparatedSources (S : Finset ℕ) := ∀ i ∈ S, ∀ j ∈ S, ∀ p : ℕ,
  p.Prime → p ∣ a i → p ∣ a j → i = j

lemma CapUp.divisor (h : CapUp H i) (hr : Regime l B)
    (hm : B ≤ M) (hb : (l:ℝ)*lg (M^(2*l^3)) ≤ H) (hp : p.Prime) (hd : p ∣ a i) :
    M^(2*l^3) < p ∧ H < (l:ℝ)*lg p ∧ lg p ≤ H ∧ a (i+1) ≤ p^l := by
  have hi := h.1
  have hl := hr.1
  have hb' := hm.trans (Nat.le_self_pow (by positivity : 2*l^3 ≠ 0) M)
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hgt : M^(2*l^3) < p := by
    by_contra! hle
    have hh := lg_le (by omega : 0 < a (i+1))
      ((hr.2.2.1 _ hb').2 _ (by omega) p hp hd hle)
    rw [lg_pow] at hh
    exact h.sizes.2.1.not_ge (hh.trans hb)
  have hv := (hr.2.2.1 _ (hb'.trans hgt.le)).2 _ (by omega) p hp hd le_rfl
  have hy' := lg_le (by omega : 0 < a (i+1)) hv
  rw [lg_pow] at hy'
  exact ⟨hgt,h.sizes.2.1.trans_le hy',
    (lg_le hp.pos (Nat.le_of_dvd (by omega) hd)).trans h.sizes.1,hv⟩

lemma CapUp.separated (h : CapUp H i) (h' : CapUp H j)
    (hp : p.Prime) (hd : p ∣ a i) (hd' : p ∣ a j) : i = j := by
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact (h.no_repeat h' hlt hp hd hd').elim
  · exact he
  exact (h'.no_repeat h hgt hp hd' hd).elim

#print axioms CapUp.divisor
