import Bfiber
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

noncomputable def skipK (R Y : ℕ) : Finset ℕ :=
  (crowded Y R ∪ overlap Y (threshold R) ∪ (badSimple R Y ∪ badSlope R Y) ∪
    smoothSet Y (levelR R ^ 1000)) ∪ anyK Y (levelR R) (missingMod R Y)

lemma skip_light : Light skipK :=
  (((crowded_light.union overlap_light).union both_light).union smooth_light).union
    (missing_light_for (F:=rowK) (fun hm hd => rowK_card hm hd))

lemma cofactor_full {R Y p k : ℕ} (hr : High R) (he : scale p = R) (hpr : Nat.Prime p)
    (h2p : 2*p ≤ Y) (hk : k < p^2) (hkp : k - carmichael k = p) (hout : k ∉ skipK R Y) :
    ∀ l ∈ smallMods R, R ≤ l * cnt l k := by
  have hV := level_ge R
  have hR := hr.hr
  have hvp := scale_prime he (by omega)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk hkp
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  have hq : ∃ q ∈ k.primeFactors, levelR R^1000 < q := by
    by_contra! hq
    exact hout (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,
      hsq,fun q hq' => Nat.mem_primesLE.mpr ⟨hq q hq',Nat.prime_of_mem_primeFactors hq'⟩⟩)))
  obtain ⟨m,hm,hms,q,hprq,heq,_,g,hg,_,_,hrow⟩ :=
    rowK_mem hV hpr hvp hpk hx hsq hkp hn hq
  have hd : m ∣ k := heq.symm ▸ dvd_mul_right ..
  intro l hl
  by_contra! hc
  have hcnt : cnt l m ≤ cnt l k :=
    card_le_card (filter_subset_filter _ (Nat.primeFactors_mono hd hsq.ne_zero))
  have hmem : m ∈ missingMod R Y := mem_biUnion.mpr ⟨l,hl,mem_filter.mpr
    ⟨hm,hms,lt_of_le_of_lt (Nat.mul_le_mul_left _ hcnt) hc⟩⟩
  exact hout (mem_union_right _ (mem_biUnion.mpr
    ⟨m,hmem,mem_biUnion.mpr ⟨g,hg,hrow⟩⟩))

open scoped Classical in
noncomputable def fullPool (R Y i : ℕ) :=
  (multiCo (smallMods R) R Y i).filter (FullMod R)

lemma pool_mem {R Y p k : ℕ} (hr : High R) (hs : scale p = R)
    (hpr : p.Prime) (hp : 2*p ≤ Y) (hy : Y ≤ sizeR R)
    (hk : k < p^2) (he : k - carmichael k = p) (hout : k ∉ skipK R Y) :
    ∃ i ∈ Icc 1 R, ∃ m ∈ fullPool R Y i, ∃ q, q.Prime ∧ k=m*q ∧ q = k.primeFactors.sup id ∧
      k ∈ (evenCap Y R m).biUnion (rowK Y (lev R i) m) := by
  classical
  have h2 := (level_ge R).trans_lt (hr.hV.trans_lt (hr.p_gt hs))
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk he
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  have hcnt := cofactor_full hr hs hpr hp hk he hout
  unfold skipK at hout
  simp only [mem_union,not_or] at hout
  have hcard : k.primeFactors.card ≤ 40*R := le_of_not_gt fun ht =>
    hout.1.1.1.1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,ht⟩)
  have hord : Ordinary R Y k :=
    ⟨by have := hr.hr; omega,hsq,ho,hx,hcard,hout.1.1.1.2,hout.1.1.2.1,hout.1.1.2.2⟩
  have hq : ∃ q ∈ k.primeFactors, levelR R^1000 < q := by
    by_contra! hq
    exact hout.1.2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq' => Nat.mem_primesLE.mpr ⟨hq q hq',Nat.prime_of_mem_primeFactors hq'⟩⟩)
  obtain ⟨i,hi,hq',hz⟩ := choose_lev hord.hr (hx.trans hy) hq
  have hu := (level_ge R).trans (lev_bounds hi).1
  obtain ⟨m,hm,hms,q,hprq,heq,hmax,g,hg,hge,heven,hrow⟩ :=
    rowK_mem hu hpr (lev_lt hi hs) hpk hx hsq he hn hq'
  have hd : m ∣ k := heq.symm ▸ dvd_mul_right ..
  have hdq : q ∣ k := heq.symm ▸ dvd_mul_left ..
  have hsub := Nat.primeFactors_mono hd hsq.ne_zero
  have hgcap : g ≤ capG R := hge.symm ▸ hord.gcd_cap (dvd_of_eq heq.symm) hprq
  have hqc := (Nat.mem_primesLE.mp (hz (Nat.mem_primeFactors.mpr
    ⟨hprq,hdq,hsq.ne_zero⟩))).1
  have hfull : FullMod R m := by
    have hoc := (coprime_witness hpr h2 hk he).of_dvd hd (carmichael_dvd hd)
    have hom := (Nat.odd_mul.mp (heq ▸ ho : Odd (m*q))).1
    exact ⟨⟨hms,hoc⟩,cofactor_mods hr.hr hom hprq (heq ▸ hcnt)⟩
  have hmc : m ∈ fullPool R Y i :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hms,hfull.disjoint,hsub.trans hz,
      coSize hi hs hpr.pos (Nat.pos_of_ne_zero hms.ne_zero) (hpk.trans_eq heq) hqc,
      k,hord,hd⟩,hfull⟩
  exact ⟨i,hi,m,hmc,q,hprq,heq,hmax,mem_biUnion.mpr
    ⟨g,mem_filter.mpr ⟨mem_filter.mpr ⟨hg,hgcap⟩,heven⟩,hrow⟩⟩

#print axioms pool_mem
#print axioms skip_light
