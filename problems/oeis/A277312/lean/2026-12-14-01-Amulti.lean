import Arank
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

open scoped Classical in
noncomputable def multiCo (S : Finset ℕ) (R Y i : ℕ) :=
  (Icc 3 (Y / lev R i ^ 1000)).filter fun m : ℕ =>
    Squarefree m ∧ Disjoint m.primeFactors S ∧
    m.primeFactors ⊆ Nat.primesLE (capAt R i) ∧
    4*(i:ℝ)-260 ≤ (128/Real.log (capAt R i)) * Real.log m ∧
    ∃ k, Ordinary R Y k ∧ m ∣ k

noncomputable def multiCell (S : Finset ℕ) (R Y i : ℕ) :=
  sharpCover R Y (lev R i) (multiCo S R Y i)
noncomputable def multiCover (S : Finset ℕ) (R Y : ℕ) :=
  (Icc 1 R).biUnion (multiCell S R Y)

lemma multi_mem {R Y p : ℕ} {S : Finset ℕ} (hr : High R) (hs : scale p = R)
    (hpr : p.Prime) (hp : 2*p ≤ Y) (hy : Y ≤ sizeR R) (hw : Avoids S p) :
    p ∈ rejects R Y ∪ multiCover S R Y := by
  classical
  obtain ⟨k,hk,he,hdis⟩ := hw
  have h2 := (level_ge R).trans_lt (hr.hV.trans_lt (hr.p_gt hs))
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  by_contra h
  unfold rejects at h
  simp only [mem_union,not_or] at h
  have hb : k ∉ crowded Y R ∪ overlap Y (threshold R) ∪ (badSimple R Y ∪ badSlope R Y) ∪
      smoothSet Y (levelR R ^ 1000) := fun hm => h.1.1 (mem_image.mpr ⟨k,hm,he⟩)
  simp only [mem_union,not_or] at hb
  have hcard : k.primeFactors.card ≤ 40*R := le_of_not_gt fun ht =>
    hb.1.1.1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,ht⟩)
  have hord : Ordinary R Y k :=
    ⟨by have := hr.hr; omega,hsq,ho,hx,hcard,hb.1.1.2,hb.1.2.1,hb.1.2.2⟩
  have hq : ∃ q ∈ k.primeFactors, levelR R^1000 < q := by
    by_contra! hq
    exact hb.2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq' => Nat.mem_primesLE.mpr ⟨hq q hq',Nat.prime_of_mem_primeFactors hq'⟩⟩)
  obtain ⟨i,hi,hq',hz⟩ := choose_lev hord.hr (hx.trans hy) hq
  have hu := (level_ge R).trans (lev_bounds hi).1
  obtain ⟨m,hm,hms,q,hprq,heq,g,hg,hge,hrow⟩ :=
    row_mem_prime hu hpr (lev_lt hi hs) hpk hx hsq he hn hq'
  have hd : m ∣ k := heq.symm ▸ dvd_mul_right ..
  have hdq : q ∣ k := heq.symm ▸ dvd_mul_left ..
  have hsub := Nat.primeFactors_mono hd hsq.ne_zero
  have hgcap : g ≤ capG R := hge.symm ▸ hord.gcd_cap (dvd_of_eq heq.symm) hprq
  have hqc := (Nat.mem_primesLE.mp (hz (Nat.mem_primeFactors.mpr
    ⟨hprq,hdq,hsq.ne_zero⟩))).1
  have hmc : m ∈ multiCo S R Y i :=
    mem_filter.mpr ⟨hm,hms,hdis.mono_left hsub,hsub.trans hz,
      coSize hi hs hpr.pos (Nat.pos_of_ne_zero hms.ne_zero) (hpk.trans_eq heq) hqc,
      k,hord,hd⟩
  exact h.2 (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr
    ⟨m,hmc,mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgcap⟩,hrow⟩⟩⟩)

lemma multiCell_bound {R Y i : ℕ} (hr : High R) (hl : 1 ≤ Real.log (sizeR R))
    (hY : sizeR (R-1) ≤ Y) (hy : Y ≤ sizeR R) (S : Finset ℕ) (hi : i ∈ Icc 1 R) :
    ((multiCell S R Y i).card:ℝ) ≤
      4 * Y * sharpW R ^ 3 * (factorSave R i S * Real.log (sizeR R)) /
        (Real.log (lev R i))^2 + (Y:ℝ)/(levelR R:ℝ)^10 := by
  classical
  have hu := (level_ge R).trans (lev_bounds hi).1
  have hr' := hr.hr
  have hY2 : 2 ≤ Y := by have := block_lower (show 1 ≤ R by omega); have := level_ge R; omega
  have hτ : ∀ m ≤ Y, (divs Y m).card ≤ lev R i ^ 350 := fun m h =>
    (card_le_card (divs_mono hy)).trans ((divs_uniform hr.hr (h.trans hy)).trans
      (Nat.pow_le_pow_left (lev_bounds hi).1 _))
  have ho (m : ℕ) (hm : m ∈ multiCo S R Y i) := (mem_filter.mp hm).2.2.2.2.2
  refine (sharpCover_count hY2 hu hτ (filter_subset _ _) ho hy hr.hu).trans ?_
  have hw := sharpW_pos R
  apply _root_.add_le_add
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply rank_mass_co (capAt_ge hi) (hY2.trans hy) hl
    intro m hm
    obtain ⟨h,hs,hd,hz,he,_⟩ := mem_filter.mp hm
    exact ⟨hs,((mem_Icc.mp h).2.trans (Nat.div_le_self ..)).trans hy,hd,hz,he⟩
  · have := level_ge R
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (lev_bounds hi).1) _)

#print axioms multi_mem
#print axioms multiCell_bound
