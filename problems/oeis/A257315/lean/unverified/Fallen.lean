import ManySweeps
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}

open scoped Classical in
noncomputable def fallen (F : ℕ → ℕ) (A R₁ p : ℕ) : Finset ℕ :=
  (Finset.range (R₁+1)).filter fun c => ∃ i : Falls joint F A, a (i.val+1) = p*c

lemma mem_fallen : c ∈ fallen F A R₁ p ↔
    c ≤ R₁ ∧ ∃ i : Falls joint F A, a (i.val+1) = p*c := by
  simp only [fallen,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

lemma Ramp.cost_le (w : Ramp joint F C) (ha : C ≤ A) (hr : R₁^4 ≤ A^5)
    (hs : ∀ p ∈ S, A < p ∧ p.Prime) :
    ∑ p ∈ S, (fallen F A R₁ p).card ≤ 2 * Nat.card (Falls joint F A) := by
  classical
  let Z := S.sigma (fallen F A R₁)
  have hZ (z : ↥Z) : A < z.val.1 ∧ z.val.1.Prime ∧ z.val.2 ≤ R₁ ∧
      ∃ i : Falls joint F A, a (i.val+1) = z.val.1*z.val.2 := by
    obtain ⟨h1,h2⟩ := Finset.mem_sigma.mp z.property
    exact ⟨(hs _ h1).1,(hs _ h1).2,mem_fallen.mp h2⟩
  choose j hj using (fun z => (hZ z).2.2.2)
  let _ := w.finite_falls ha
  let f (x : ↥Z) : Bool × Falls joint F A :=
    (decide (x.val.1 = joint (j x).val),j x)
  have hf : Function.Injective f := by
    intro x y heq
    have hjxy : j x = j y := congrArg Prod.snd heq
    have hd : decide (x.val.1 = joint (j x).val) = decide (y.val.1 = joint (j y).val) :=
      congrArg Prod.fst heq
    rw [hjxy] at hd
    have he : x.val.1*x.val.2 = y.val.1*y.val.2 := by rw [← hj x,← hj y,hjxy]
    have hs' := w.common _ (j y).property.1
    have hv : a ((j y).val+1) = x.val.1*x.val.2 := by rw [← hj x,hjxy]
    have hg := (a_odd_and_ge_35 (by have := hs'.1; omega : 2 ≤ (j y).val+1)).2
    have hx := hZ x
    have hy := hZ y
    have hpq : x.val.1 = y.val.1 := by
      by_cases hxy : x.val.1 = joint (j y).val
      · simp [hxy] at hd
        exact hxy.trans hd.symm
      have hy' : y.val.1 ≠ joint (j y).val := by intro h; simp [hxy,h] at hd
      exact cofactor_single (by have := w.low; omega) hr hs'.2.1
        ((w.grows A).trans_lt (j y).property.2.1) hx.2.1 hy.2.1 hy.1 hxy hy'
        (by rw [← hv]; omega) hx.2.2.1 (hv ▸ hs'.2.2.2) he
    rw [hpq] at he
    exact Subtype.ext (Sigma.ext hpq (heq_of_eq (Nat.eq_of_mul_eq_mul_left hy.2.1.pos he)))
  let _ := Fintype.ofFinite (Falls joint F A)
  have hb := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at hb
  rw [Nat.card_eq_fintype_card,← Finset.card_sigma]
  exact hb

open scoped Classical in
noncomputable def defects (A p r : ℕ) : Finset ℕ :=
  (Finset.range (r+1)).filter fun c => 2 ≤ c ∧ (p*c-32).Prime ∧ ¬(A < c ∧ c.Prime)

lemma mem_defects : c ∈ defects A p r ↔
    c ≤ r ∧ 2 ≤ c ∧ (p*c-32).Prime ∧ ¬(A < c ∧ c.Prime) := by
  simp only [defects,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

#print axioms Ramp.cost_le


lemma SweepBand.defects_le (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ U, F U ^ e ≤ U^(e+1))
    (hs : Shared p i) (hl : X < p) (heq : a (i+1) = p*r) (hu : r ≤ R₁) :
    (defects A p r).card ≤ (fallen F A R₁ p).card := by
  apply Finset.card_le_card
  intro c hmem
  obtain ⟨hcr,h2,hok,hbad⟩ := mem_defects.mp hmem
  have h0 : p*c-32+32 = p*c := by have := hok.two_le; omega
  obtain ⟨j,hj,hj'⟩ := saturated_incl hs.1 hs.2.1 hs.2.2.1 hok
    (by rw [h0]; exact dvd_mul_right _ _) (by rw [h0,heq]; exact Nat.mul_le_mul_left _ hcr)
  rw [h0] at hj'
  obtain ⟨hc,ha,_⟩ := h.ax w
  have h3 : 3 ≤ j := by
    have hgt := ((w.low.trans hc).trans ha).trans_lt (hl.trans_le
      (Nat.le_mul_of_pos_right p (by omega : 0 < c)))
    by_contra! hlt
    interval_cases j
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  obtain ⟨j,rfl⟩ : ∃ u, j = u+1 := ⟨j-1,by omega⟩
  have hf := w.composite_fall he hp h.base h.narrow hs.2.1 (h.lower.trans_lt hl)
    (by omega : 2 ≤ j) hj' h2 (hcr.trans hu) hbad
  exact mem_fallen.mpr ⟨hcr.trans hu,⟨j,by omega,hf⟩,hj'⟩

lemma PureEdge.no_defects (h : PureEdge A Y p r) : (defects A p r).card = 0 := by
  rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
  intro c hc
  obtain ⟨hl,h2,hok,hbad⟩ := mem_defects.mp hc
  exact hbad (h.test c h2 hl hok)

#print axioms SweepBand.defects_le

