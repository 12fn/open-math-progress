import Ahalf
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma ordinary_split {R Y p k : ℕ} {n : ℕ} {F : ℕ → Finset ℕ} (hF : Limited n F) (hr : High R) (hs : scale p = R)
    (hpr : p.Prime) (hpk : p < k) (hk : Ordinary R Y k)
    (he : k - carmichael k = p) (hn : ¬k.Prime) (hdis : Hits (palette n) F k.primeFactors)
    (hq : ∃ q ∈ k.primeFactors, levelR R ^ 1000 < q) :
    p ∈ anyCover Y (levelR R) (middle R Y) ∪ splitCover n F R Y := by
  classical
  let U := boost R
  have hu : 2 ≤ U := (level_ge R).trans hr.hV
  have hpU := hr.p_gt hs
  by_cases hq' : ∃ q ∈ k.primeFactors, U^1000 < q
  · refine mem_union_right _ ?_
    obtain ⟨m,hm,hms,q,hprq,heq,g,hg,hge,hrow⟩ :=
      row_mem_prime hu hpr hpU hpk hk.hy hk.hs he hn hq'
    have hd : m ∣ k := heq.symm ▸ dvd_mul_right ..
    have hsub := Nat.primeFactors_mono hd hk.hs.ne_zero
    have hgcap : g ≤ capG R := hge.symm ▸ hk.gcd_cap (dvd_of_eq heq.symm) hprq
    have hmc : m ∈ splitCo n F R Y :=
      mem_filter.mpr ⟨hm,hms,after_removal hF.1 (mem_Icc.mp hm).1 hprq
        (by rw [← heq]; exact hdis),k,hk,hd⟩
    exact mem_biUnion.mpr ⟨m,hmc,mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hgcap⟩,hrow⟩⟩
  · refine mem_union_left _ ?_
    push Not at hq'
    apply anyCover_mem_prime (level_ge R) hpr (hr.hV.trans_lt hpU) hpk hk.hy hk.hs he hn hq
    intro m hm hms hd hmul q hprq heq
    have hdq : q ∣ k := heq.symm ▸ dvd_mul_left ..
    have hqcut := hq' q (Nat.mem_primeFactors.mpr ⟨hprq,hdq,hk.hs.ne_zero⟩)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le
      (pow_pos (show 0 < levelR R by have := level_ge R; omega) 1000)).mpr hmul⟩,hms,?_,?_⟩
    · exact fun r h => Nat.mem_primesLE.mpr
        ⟨hq' r (Nat.primeFactors_mono hd hk.hs.ne_zero h),Nat.prime_of_mem_primeFactors h⟩
    · exact hr.large_m hs hpr.pos (by omega) (hpk.trans_eq heq) hqcut

lemma splitCover_mem {R Y p : ℕ} {n : ℕ} {F : ℕ → Finset ℕ} (hF : Limited n F) (hr : High R) (hs : scale p = R)
    (hpr : p.Prime) (hp : 2*p ≤ Y) (hw : Rainbow (palette n) F p) :
    p ∈ rejects R Y ∪ splitCover n F R Y := by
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
  exact (mem_union.mp (ordinary_split hF hr hs hpr hpk hord he hn hdis hq)).elim h.1.2 h.2

lemma splitCover_bound {R Y : ℕ} (hr : High R) (hl : 1 ≤ Real.log (sizeR R))
    (hY : sizeR (R-1) ≤ Y) (hy : Y ≤ sizeR R) {n : ℕ} {F : ℕ → Finset ℕ} (hn : 2 ≤ n) (hf : Limited n F) :
    ((splitCover n F R Y).card:ℝ) ≤
      4 * Y * sharpW R ^ 3 *
        ((2*Real.exp 5/(n:ℝ)^10) * Real.log (sizeR R)) / (Real.log (boost R))^2 +
          (Y:ℝ)/(boost R:ℝ)^10 := by
  classical
  have hu := (level_ge R).trans hr.hV
  have hr' := hr.hr
  have hY2 : 2 ≤ Y := by have := block_lower (show 1 ≤ R by omega); have := level_ge R; omega
  have hτ : ∀ m ≤ Y, (divs Y m).card ≤ boost R^350 := fun m h =>
    (card_le_card (divs_mono hy)).trans ((divs_uniform hr.hr (h.trans hy)).trans
      (Nat.pow_le_pow_left hr.hV _))
  have ho (m : ℕ) (hm : m ∈ splitCo n F R Y) := (mem_filter.mp hm).2.2.2
  refine (sharpCover_count hY2 hu hτ (filter_subset _ _) ho hy hr.hu).trans ?_
  have hw := sharpW_pos R
  exact add_le_add_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (splitCo_mass hn hf (hY2.trans hy) hl hy) (by positivity))
      (sq_nonneg _)) _


#print axioms splitCover_bound
#print axioms splitCover_mem
