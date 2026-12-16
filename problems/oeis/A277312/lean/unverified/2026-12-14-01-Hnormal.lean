import Htilt
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma ordinary_of_kept {R Y p k : ℕ} (hR : 1 ≤ R) (hp : p.Prime) (hp2 : 2 < p)
    (hY : 2*p ≤ Y) (hk : k < p^2) (he : k - carmichael k = p)
    (hskip : k ∉ skipK R Y) : Ordinary R Y k := by
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp hp2.ne' hk he
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  unfold skipK at hskip
  simp only [mem_union,not_or] at hskip
  have hcard : k.primeFactors.card ≤ 40*R := le_of_not_gt fun ht =>
    hskip.1.1.1.1 (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,ht⟩)
  exact ⟨hR,hsq,ho,hx,hcard,hskip.1.1.1.2,hskip.1.1.2.1,hskip.1.1.2.2⟩

theorem high_drop_regular {ε : ℝ} (he : 0 < ε) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      dropLog k ≤ (1+5*ε)*logScale R*Real.log R + 1 + ε*R*Real.log R := by
  obtain ⟨D,hd,h⟩ := rad_light
  have hh := ((skip_light.union h).union (single_light he)).image gapPrime
  refine ⟨_,hh.union (risky_light hd he),?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hs Y hY hy hout k hk hkp
  rw [mem_union,not_or] at hout
  have hv := scale_prime hs hr
  have hV := level_ge R
  have hp2 := hV.trans_lt hv
  have hout' : k ∉ (skipK R Y ∪ highRad D R Y) ∪ (divPool R).biUnion (largeSingle ε R Y) :=
    fun h' => hout.1 (mem_image.mpr ⟨k,h',hkp⟩)
  simp only [mem_union,not_or] at hout'
  have hord := ordinary_of_kept hr hp hp2 hY hk hkp hout'.1.1
  have hdv : k ∈ divPool R := mem_divPool.mpr ⟨Y,hy,k,hord,dvd_refl _⟩
  have hrk : ∑ q ∈ k.primeFactors, radCharge R q ≤ D * R * Real.log R :=
    le_of_not_gt fun ht => hout'.1.2 (mem_filter.mpr ⟨hdv,hord.hy,ht⟩)
  obtain ⟨hpk,_,hsq,hn⟩ := witness_shape hp hp2.ne' hk hkp
  have hq : ∃ q ∈ k.primeFactors, levelR R^1000 < q := by
    by_contra! hq
    exact hout'.1.1 (mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,hord.hy⟩,hsq,fun q hq' =>
        Nat.mem_primesLE.mpr ⟨hq q hq',Nat.prime_of_mem_primeFactors hq'⟩⟩)))
  by_contra! hbad
  refine hout.2 (anyCover_mem_prime hV hp hv hpk hord.hy hsq hkp hn hq ?_)
  intro m hm hms hmk hmul q hpr heq
  have hfm : m ∈ divPool R := mem_divPool.mpr ⟨Y,hy,k,hord,hmk⟩
  have ht : Real.log ((q-1).gcd (carmichael m)) ≤ ε*R*Real.log R := by
    by_contra! ht
    have ha := Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero)
      (show q ∣ k from heq.symm ▸ dvd_mul_left ..)
    apply hout'.2
    refine mem_biUnion.mpr ⟨m,hfm,mem_image.mpr ⟨q,mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨ha.trans (hord.hy.trans hy),hpr⟩,?_,ht⟩,heq.symm⟩⟩
    exact heq ▸ hord.hy
  have hstep := drop_step (by omega : 0 < m) hpr
    (hord.odd_of_dvd (show q ∣ k from heq.symm ▸ dvd_mul_left ..)) (heq ▸ hsq)
  rw [← heq] at hstep
  exact mem_filter.mpr ⟨hfm,mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le
    (by positivity : 0 < levelR R^1000)).mpr hmul⟩,(rad_dom hord hmk).trans hrk,
    by linarith only [hstep,ht,hbad]⟩
#print axioms high_drop_regular

end OMA.A277312
