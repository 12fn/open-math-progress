import FirstHole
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
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}
variable {w : ℕ → ℝ}

structure HoleLink (l b X U p r v y : ℕ) : Prop extends JointLink l b X p r v y where
  left : p ≤ U
  right : U < r
  width : p < 4^(r-p)
  power : r ≤ p^(l-1)

def HoleChoice (l b X U p r v y : ℕ) : Prop :=
  (∀ d ≥ 2, (r*d-32).Prime → U < d^l ∧ r < d^(l*(l-1))) ∨
  (∃ c, LeastMultiplier r c ∧ c^l ≤ U ∧ (y = r ∨ y = r*c) ∧
    ∃ q s x z, HoleLink l b X U q s x z ∧ JointOrder p v y x z ∧ r*c ≠ x ∧ r*c ≠ z)

lemma AboveGap.hole_link (h : AboveGap U i) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) (hu : (X^l)^l ≤ U)
    (hh : ∀ r : ℕ, U < r → r.Prime → U < 4^(r-U)) :
    HoleLink l b X U (joint i) (joint (i+1)) (a (i+1)) (a (i+2)) := by
  have hl := h.link hr hx hs hd hu
  have hp := h.low
  have hv := hl.first.two_le
  have he := hr.1
  refine ⟨hl,h.low,h.high,
    (hp.trans_lt (hh _ h.high hl.target)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  apply Nat.le_of_mul_le_mul_left _ hl.source.pos
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ l)]
  exact (Nat.le_of_dvd (by omega) hl.prod).trans hl.bound

lemma FirstGap.choice (h : FirstGap U i) (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (hs : Sealed b D) (hd : D ≤ X) (hu : (X^l)^l ≤ U)
    (hh : ∀ r : ℕ, U < r → r.Prime → U < 4^(r-U)) :
    HoleChoice l b X U (joint i) (joint (i+1)) (a (i+1)) (a (i+2)) := by
  have hl := hr.1
  have hp := h.toAboveGap.hole_link hr hx hs hd hu hh
  have hv := hp.power.trans (Nat.pow_le_pow_left h.low (l-1))
  have hb := (Nat.pow_le_pow_left (hx.trans (hr.2.2.1 _ hx).1) l).trans hu
  by_cases ht : ∃ d ≥ 2, (joint (i+1)*d-32).Prime ∧ d^l ≤ U
  · obtain ⟨d,h2,hpr,hdu⟩ := ht
    obtain ⟨c,hcd,hc⟩ := (Hit.iff_prime.mpr (show ∃ t ≤ d,
      2 ≤ t ∧ (joint (i+1)*t-32).Prime from ⟨_,le_rfl,h2,hpr⟩)).least
    have hcu := (Nat.pow_le_pow_left hcd l).trans hdu
    obtain ⟨u,hu',he,he',hlow⟩ := h.return_low hr hb hc hcu
    obtain ⟨j,hj,hj',_⟩ := first_above hnp (by omega : 2 ≤ u) hlow
    refine .inr ⟨c,hc,hcu,he,_,_,_,_,hj'.hole_link hr hx hs hd hu hh,
      joint_order h.time (by omega),?_,?_⟩
    · rw [← he']; exact a_ne_of_lt (by omega) (by omega)
    rw [← he']; exact a_ne_of_lt (by omega) (by omega)
  refine .inl fun d h2 hpr => ?_
  have hg : U < d^l := lt_of_not_ge fun hg => ht ⟨d,h2,hpr,hg⟩
  rw [pow_mul]
  exact ⟨hg,hv.trans_lt (Nat.pow_lt_pow_left hg (by omega))⟩

def EveryHole (l : ℕ) : Prop := ∀ b : ℕ, ∃ T, ∀ X ≥ T, ∀ V ≥ (X^l)^l,
  ∃ U ≥ V, U ≤ 18*V ∧ ∃ p r v y, HoleLink l b X U p r v y ∧ HoleChoice l b X U p r v y

theorem every_hole (hnp : ¬Perm) (hr : Regime l B) : EveryHole l := by
  intro b
  obtain ⟨D,hs⟩ := seal_exists hnp b
  refine ⟨max (joint 2) (max B D),fun X hx V hv => ?_⟩
  have h1 := (hr.2.2.1 X (by omega)).1
  have h2 := (hr.2.2.1 (X^l) (by omega)).1
  obtain ⟨U,hu,hup,hh⟩ := even_hole (show 4 ≤ V by have := hr.2.1; omega)
  obtain ⟨i,_,hi,hfirst⟩ := first_above hnp le_rfl (by omega : joint 2 ≤ U)
  have hf : FirstGap U i := ⟨hi,hfirst⟩
  exact ⟨U,hu,hup,_,_,_,_,hi.hole_link hr (by omega) hs (by omega) (by omega) hh,
    hf.choice hnp hr (by omega) hs (by omega) (by omega) hh⟩
#print axioms every_hole
