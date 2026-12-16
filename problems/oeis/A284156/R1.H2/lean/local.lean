import Base
namespace EvenAliquot
open Filter Finset OMA.S_oeis_a284156 OMA.R_oeis_a284156_R1

noncomputable def cost (D T : ℕ) (δ : ℝ) (i : ℕ) :=
  badMod (T * D.factorial) i + (aliSlope i - smallSlope D i) / δ

lemma cost_mean {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ᶠ x in atTop, meanAt (cost D T δ) x < ε := by
  have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq
    (ε*δ/4) (by positivity)
  let D := N+2
  have hD : 2 ≤ D := by omega
  refine ⟨D,hD,?_⟩
  have hm := mod_sparse (T*D.factorial) (by positivity)
  filter_upwards [hm.eventually_lt_const (show 0 < ε/2 by positivity),
    eventually_ge_atTop D] with x hx hx'
  have h := hN (x+1) (by omega) (D+1) (by omega)
  rw [Real.dist_eq] at h
  have ht := slope_error hD hx'
  rw [sum_Ico_eq_sub _ (by omega)] at ht
  have he : meanAt (fun i => aliSlope i - smallSlope D i) x / δ < ε/2 := by
    rw [div_lt_iff₀ hδ]
    linarith [(le_abs_self _).trans_lt h]
  rw [show meanAt (cost D T δ) x = meanAt (badMod (T * D.factorial)) x +
      meanAt (fun i => aliSlope i - smallSlope D i) x / δ by
    unfold cost meanAt
    rw [sum_add_distrib, ← sum_div, add_div, div_right_comm]]
  linarith

lemma good_cost {D T i : ℕ} {δ : ℝ} (hδ : 0 < δ) (h : cost D T δ i < 1) :
    T * D.factorial ∣ sig (i+1) ∧ aliSlope i - smallSlope D i < δ := by
  unfold cost badMod at h
  split at h
  next hh =>
    refine ⟨hh, ?_⟩
    rw [zero_add, div_lt_iff₀ hδ, one_mul] at h
    exact h
  next => linarith [div_nonneg (sub_nonneg.mpr (slope_le D i)) hδ.le]

lemma ali_product {i : ℕ} (he : Even (i+1)) :
    ((i+1:ℕ):ℝ) * aliSlope i = 2 * s (i+1) := by
  rw [aliSlope, if_pos he]
  have h : ((i+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp

lemma close_pair {D T i j x : ℕ} {δ : ℝ} (hD : 2 ≤ D) (hδ : 0 < δ)
    (hi : cost D T δ i < 1) (hj : cost D T δ j < 1)
    (he : Even (i+1)) (he' : Even (j+1)) (hij : i < j) (hx : j < x)
    (heq : s (i+1) = s (j+1)) : Nat.ModEq T i j ∧ (j:ℝ) - i < δ * x := by
  obtain ⟨hu,hi'⟩ := good_cost hδ hi
  obtain ⟨hv,_⟩ := good_cost hδ hj
  unfold sig at hu hv
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, ← s, heq] at hu
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, ← s] at hv
  have hmod := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (s (j+1)))
    ((Nat.modEq_zero_iff_dvd.mpr hu).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm)
  have hres := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hmod
  refine ⟨hres.of_dvd (dvd_mul_right _ _), ?_⟩
  have hper := slope_period hD
  have ha : smallSlope D i = smallSlope D j := by
    rw [← hper.map_mod_nat i, ← hper.map_mod_nat j, show i % D.factorial = j % D.factorial from hres.of_dvd (dvd_mul_left D.factorial T)]
  have hb : 1 ≤ smallSlope D j := by
    rw [smallSlope, if_pos he']
    linarith [truncRatio_lower hD he']
  have hh := ali_product he
  rw [heq, ← ali_product he'] at hh
  rw [ha] at hi'
  have hx' : (i:ℝ)+1 ≤ x := by exact_mod_cast (by omega : i+1 ≤ x)
  have hij' : (i:ℝ) < j := by exact_mod_cast hij
  push_cast at hh
  nlinarith [mul_lt_mul_of_pos_left hi' (by positivity : 0 < (i:ℝ)+1),
    mul_le_mul_of_nonneg_left (slope_le D j) (by positivity : 0 ≤ (j:ℝ)+1),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hij'.le)]

theorem localize_collisions {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) < ε*x ∧
      ∀ i j : ℕ, i < j → j < x → i ∉ E → j ∉ E → Even (i+1) → Even (j+1) →
      s (i+1) = s (j+1) → Nat.ModEq T i j ∧ (j:ℝ) - i < δ*x := by
  obtain ⟨D,hD,hm⟩ := cost_mean hT hδ hε
  filter_upwards [hm, eventually_gt_atTop 0] with x hx hx'
  let E := (range x).filter fun i => 1 ≤ cost D T δ i
  refine ⟨E, ?_, ?_⟩
  · rw [meanAt, div_lt_iff₀ (by positivity : (0:ℝ) < x)] at hx
    unfold E
    rw [← sum_boole]
    refine lt_of_le_of_lt (sum_le_sum ?_) hx
    intro i _
    split
    next h => exact h
    next =>
      have h := div_nonneg (sub_nonneg.mpr (slope_le D i)) hδ.le
      unfold cost badMod
      split <;> linarith
  · intro i j hij hj hi' hj' he he' heq
    have hgood (u : ℕ) (hu : u < x) (hne : u ∉ E) : cost D T δ u < 1 :=
      lt_of_not_ge fun h => hne (mem_filter.mpr ⟨mem_range.mpr hu,h⟩)
    exact close_pair hD hδ (hgood i (hij.trans hj) hi') (hgood j hj hj') he he' hij hj heq


def value (i : ℕ) := s (i+1)

noncomputable def repeats (A : Finset ℕ) :=
  A.filter fun j => ∃ i ∈ A, i < j ∧ value i = value j

noncomputable def nearby (A : Finset ℕ) (T x : ℕ) (δ : ℝ) : Finset ℕ := by
  classical
  exact A.filter fun j => ∃ i ∈ A, i < j ∧ value i = value j ∧
    Nat.ModEq T i j ∧ (j:ℝ) - i < δ*x

theorem repeats_local {T : ℕ} (hT : 0 < T) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ A : Finset ℕ, (∀ i ∈ A, i < x ∧ Even (i+1)) →
      (((repeats A \ nearby A T x δ).card : ℕ) : ℝ) < ε*x := by
  classical
  filter_upwards [localize_collisions hT hδ (show 0 < ε/2 by positivity)] with x hx
  obtain ⟨E,hE,hcl⟩ := hx
  intro A hA
  let B := repeats A \ nearby A T x δ
  have hno {j : ℕ} (hj : j ∈ B \ E) {i : ℕ} (hi : i ∈ A) (hij : i < j)
      (hv : value i = value j) : i ∈ E := by
    obtain ⟨hb, hje⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp hb
    have ha := hA j (mem_filter.mp hr).1
    by_contra he
    exact hn (mem_filter.mpr ⟨(mem_filter.mp hr).1, i, hi, hij, hv,
      hcl i j hij ha.1 he hje (hA i hi).2 ha.2 hv⟩)
  have hmap : Set.MapsTo value ↑(B \ E) ↑(E.image value) := by
    intro j hj
    obtain ⟨_,i,hi,hij,hv⟩ := mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1
    exact mem_image.mpr ⟨i,hno hj hi hij hv,hv⟩
  have hinj : Set.InjOn value ↑(B \ E) := by
    intro i hi j hj hv
    have hiA := (mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1).1
    have hjA := (mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1).1
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((Finset.mem_sdiff.mp hi).2 (hno hj hiA h hv))
    · exact h
    · exact False.elim ((Finset.mem_sdiff.mp hj).2 (hno hi hjA h hv.symm))
  have hle := (card_le_card_of_injOn value hmap hinj).trans card_image_le
  have hsub : B ⊆ (B \ E) ∪ E := by
    intro i hi
    by_cases h : i ∈ E
    · exact mem_union_right _ h
    · exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have hc : (B.card:ℝ) ≤ 2 * (E.card:ℝ) := by
    have := (card_le_card hsub).trans (card_union_le _ _)
    exact_mod_cast (by omega : B.card ≤ 2*E.card)
  change (B.card:ℝ) < ε*x
  linarith
#print axioms repeats_local

lemma repeats_count (A : Finset ℕ) :
    (repeats A).card + (A.image value).card = A.card := by
  have hsub : repeats A ⊆ A := filter_subset _ _
  have hb : (A \ repeats A).card = (A.image value).card := by
    apply card_bij (fun i _ => value i)
    · intro i hi
      exact mem_image_of_mem _ (Finset.mem_sdiff.mp hi).1
    · intro i hi j hj hv
      obtain ⟨hi,hni⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hj,hnj⟩ := Finset.mem_sdiff.mp hj
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (hnj (mem_filter.mpr ⟨hj,i,hi,h,hv⟩))
      · exact h
      · exact False.elim (hni (mem_filter.mpr ⟨hi,j,hj,h,hv.symm⟩))
    · intro y hy
      let B := A.filter fun i => value i = y
      have hn : B.Nonempty := by
        obtain ⟨i,hi,h⟩ := mem_image.mp hy
        exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
      obtain ⟨hi,hv⟩ := mem_filter.mp (min'_mem B hn)
      refine ⟨B.min' hn, Finset.mem_sdiff.mpr ⟨hi,?_⟩,hv⟩
      intro hr
      obtain ⟨_,j,hj,hlt,hjv⟩ := mem_filter.mp hr
      exact (not_lt_of_ge (min'_le B j (mem_filter.mpr ⟨hj,hjv.trans hv⟩))) hlt
  rw [← hb, card_sdiff_of_subset hsub, Nat.add_sub_of_le (card_le_card hsub)]
#print axioms repeats_count
