import LatePeak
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

structure SiteFamily (l M : ℕ) (H R : ℝ) (S : Finset ℕ) : Prop where
  hi : 0 < H
  interval : H ≤ (l:ℝ)^2 * R
  record : ∀ J ≤ H, H ≤ 2*(l:ℝ)^2*J → capCount J ≤ capCount H
  many : capCount H + 2*capCount R < 2*S.card
  site : ∀ i ∈ S, Site l M H R i
  sep : SeparatedSources S

lemma CapUp.site (h : CapUp J i) (hr : Regime l B) (hm : B ≤ M)
    (hb : (l:ℝ)*lg (M^(2*l^3)) ≤ J)
    (hu : J ≤ H) (hv : H ≤ (l:ℝ)*J) (hr' : (l:ℝ)*R ≤ J) :
    Site l M H R i := by
  have hl : (0:ℝ) < l := by have := hr.1; positivity
  refine ⟨⟨J,h,hu⟩,h.1,?_⟩
  intro p hp hd
  obtain ⟨hp',hg,hb',hd'⟩ := h.divisor hr hm hb hp hd
  refine ⟨hp',lt_of_mul_lt_mul_left (hr'.trans_lt hg) hl.le,?_,hb'.trans hu,hd'⟩
  rw [sq,mul_assoc]
  exact hv.trans_lt (mul_lt_mul_of_pos_left hg hl)

lemma sites (hnp : ¬Perm) (hr : Regime l B) (hm : B ≤ M) :
    ∃ H R S, SiteFamily l M H R S := by
  have hl : (2:ℝ) ≤ l := by exact_mod_cast hr.1
  have hl' : (0:ℝ) < l := by linarith
  let T := max 1 (max (lg (capped 4)) ((l:ℝ)*lg (M^(2*l^3))))
  obtain ⟨H,hH,hmax⟩ := cap_late_record hnp hr ((l:ℝ)*T)
  let J := H/(l:ℝ)
  let R := J/(l:ℝ)
  have he : (l:ℝ)*J = H := mul_div_cancel₀ H hl'.ne'
  have he' : (l:ℝ)*R = J := mul_div_cancel₀ J hl'.ne'
  have ht : T ≤ J := le_of_mul_le_mul_left (hH.trans_eq he.symm) hl'
  obtain ⟨h1,h2,h3⟩ := (show 1 ≤ J ∧ lg (capped 4) ≤ J ∧ (l:ℝ)*lg (M^(2*l^3)) ≤ J
    by simpa [T] using ht)
  have hj : J ≤ H := by nlinarith
  have hh : 0 < H := by linarith
  have hu : H ≤ (l:ℝ)*H := by nlinarith
  have hv : (l:ℝ)^2 * R = H := by rw [sq,mul_assoc,he',he]
  obtain ⟨S,hs,hsu⟩ := cap_up_set hnp (h2.trans hj)
  by_cases hc : 2*capCount J ≤ capCount H
  · refine ⟨H,J,S,hh,by rw [sq,mul_assoc,he]; exact hu,hmax,by omega,?_,?_⟩
    · exact fun _ hi => (hsu _ hi).site hr hm (h3.trans hj) le_rfl hu he.le
    exact fun _ hi _ hj _ => (hsu _ hi).separated (hsu _ hj)
  obtain ⟨U,hU,hup⟩ := cap_up_set hnp h2
  have hcross {i j p} (hi : i ∈ S) (hj : j ∈ U) (hp : Nat.Prime p)
      (hd : p ∣ a i) (hd' : p ∣ a j) : False := by
    have hgt := ((hsu _ hi).divisor hr hm (h3.trans (show J ≤ H by nlinarith)) hp hd).2.1
    have hle := ((hup _ hj).divisor hr hm h3 hp hd').2.2.1
    exact hgt.not_ge ((mul_le_mul_of_nonneg_left hle hl'.le).trans_eq he)
  have hd : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := (hsu _ hi).1
    have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
    exact hcross hi hj (Nat.minFac_prime (by omega : a i ≠ 1)) (Nat.minFac_dvd _) (Nat.minFac_dvd _)
  have hk := hmax R (le_of_mul_le_mul_left (he'.le.trans (show J ≤ (l:ℝ)*H by linarith)) hl')
    (by rw [mul_assoc,hv]; linarith)
  refine ⟨H,R,S ∪ U,hh,hv.ge,hmax,by rw [Finset.card_union_of_disjoint hd]; omega,?_,?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact (hsu _ hi).site hr hm (h3.trans hj) le_rfl hu (he'.le.trans hj)
    exact (hup _ hi).site hr hm h3 hj he.ge he'.le
  intro i hi j hj p hp hd hd'
  rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
  · exact (hsu _ hi).separated (hsu _ hj) hp hd hd'
  · exact (hcross hi hj hp hd hd').elim
  · exact (hcross hj hi hp hd' hd).elim
  exact (hup _ hi).separated (hup _ hj) hp hd hd'

#print axioms sites
