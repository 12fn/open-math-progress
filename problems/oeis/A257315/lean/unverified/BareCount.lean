import GapLinks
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

def BareTest (l p : ℕ) : Prop :=
  p.Prime ∧ (∀ c ≥ 2, (p*c-32).Prime → (p*c)^2 ≤ c^(l^2)) ∧
  ((∀ c ≥ 2, c < p → (p*c-32).Prime → p*c < c.minFac^(l^2)) ∨
    (PrimeOption l p ∧ ∃ e ≥ 2, e < p ∧ (p*e-32).Prime ∧ p < e.minFac^l ∧
      ∀ c ≥ 2, c ≤ e → (p*c-32).Prime → p*c < c.minFac^(2*l)))

open scoped Classical in
noncomputable def bareSet (l X : ℕ) := (Finset.range (X+1)).filter (BareTest l)

lemma RaisedTest.bare (h : RaisedTest l B b p x Y) : BareTest l p := by
  refine ⟨h.prime,h.gap,?_⟩
  by_cases hh : p^2 ≤ Y
  · exact Or.inl (fun c hc hcp hpr =>
      (h.through c hc hcp ((Nat.mul_le_mul_left _ hcp.le).trans (by rwa [← sq])) hpr).1)
  obtain ⟨_,e,he⟩ := h.endcase.resolve_left hh
  have ho := h.origin.resolve_right (fun hle => hh hle.1.le)
  exact Or.inr ⟨ho,e,he.low,he.high,he.prime,he.power,he.all⟩

lemma profitable_sub (l B b X : ℕ) : profitableSet l B b X ⊆ bareSet l X := by
  classical
  intro p hp
  obtain ⟨hx,x,Y,hh,_⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hx,hh.bare⟩

def BareCount (l : ℕ) := ∃ C : ℝ, ∀ X ≥ 2, height X ≤ C + (bareSet l X).card * lg (l-1)

lemma ProfitCount.bare (h : ProfitCount l B) : BareCount l := by
  obtain ⟨C,hc⟩ := h 0
  refine ⟨C,fun X hx => (hc X hx).trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_
    (Real.log_natCast_nonneg _)) _)⟩
  exact_mod_cast Finset.card_le_card (profitable_sub l B 0 X)

lemma BareCount.strict (h : BareCount l) (hl : 2 ≤ l) : 2 < l := by
  by_contra! hle
  obtain rfl := hl.antisymm hle
  obtain ⟨C,hc⟩ := h
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (C - height 2))
  have hm' : 0 < m := by exact_mod_cast (Real.exp_pos _).trans hm
  have h1 := hc (2^m) (Nat.le_self_pow hm'.ne' 2)
  rw [height_power (by decide) hm'] at h1
  norm_num [lg] at h1
  have := (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < m)).mpr hm
  linarith

lemma bare_count (hnp : ¬Perm) (hr : Regime l B) : BareCount l :=
  ((profit_test hnp hr).count hr.1).bare

theorem perm_of_bare_deficits (hh : ∀ l > 2, ∀ C : ℝ, ∃ X ≥ 2,
    C + (bareSet l X).card * lg (l-1) < height X) : Perm := by
  by_contra hnp
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  have h := bare_count hnp hr
  have hl := h.strict hr.1
  obtain ⟨C,hc⟩ := h
  obtain ⟨X,hx,hX⟩ := hh l hl C
  exact hX.not_ge (hc X hx)
#print axioms perm_of_bare_deficits
