import Exclusions
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo last tax tax_sum share_coprime V_nonneg estimate badCount badOrder bad_even log_factorization multiples multiple_bound)
noncomputable section
set_option exponentiation.threshold 5000

open OMA.S_oeis_a270706
def range_for (n t : ℕ) := extent t ^ 4 < n ∧ 8*n+1 ≤ t^1825

lemma covering : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∃ t ≥ k, range_for n t := by
  intro k
  let b := k + 6000*2^1824
  filter_upwards [eventually_gt_atTop (extent b ^ 4)] with n hn
  have hex : ∃ u, n ≤ extent u ^ 4 := by
    refine ⟨n,?_⟩
    have h : n ≤ extent n := (Nat.le_self_pow (by decide : 456 ≠ 0) n).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))
    exact h.trans (Nat.le_self_pow (by decide) _)
  let t := Nat.find hex - 1
  have hh := Nat.find_spec hex
  have hb : b < Nat.find hex := by
    by_contra! he
    have : extent (Nat.find hex)^4 ≤ extent b^4 := by unfold extent;gcongr;exact he
    omega
  have ht : b ≤ t := by unfold t;omega
  have h1 : 6000*2^1824 ≤ t := by unfold b at ht;omega
  have ht0 : 0 < t := by omega
  have hl : extent t^4 < n := lt_of_not_ge (Nat.find_min hex (by unfold t;omega : t < Nat.find hex))
  have hu : n ≤ extent (2*t)^4 := by
    apply hh.trans
    have : Nat.find hex ≤ 2*t := by unfold t;omega
    unfold extent;gcongr;exact this
  refine ⟨t,by unfold b at ht;omega,hl,?_⟩
  rw [extent,mul_pow,←pow_mul,mul_pow] at hu
  have h2 : 1 ≤ t^1824 := pow_pos ht0 _
  have h3 : 8*n+1 ≤ 6000*2^1824*t^1824 := by
    have h4 := Nat.le_mul_of_pos_left (t^1824) (by positivity : 0 < 2^1824)
    norm_num at hu h4 ⊢
    omega
  apply h3.trans
  rw [show t^1825 = t^1*t^1824 by ring]
  exact Nat.mul_le_mul_right _ (h1.trans (Nat.le_self_pow (by decide) _))


lemma local_tax {m t : ℕ} (ht : 1 < t)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^40 < p ∧ 5 < p)
    (hr : ∀ p ∈ excess t 384, ¬p^2 ∣ m)
    {p : ℕ} (hp : p ∈ m.primeFactors) :
    (badOrder m p:ℝ) ≤ (m.factorization p:ℝ)*log p/(384*log t) +
      if p ∈ excess t 384 then fee t p else 0 := by
  obtain ⟨hp0,hd,hm⟩ := Nat.mem_primeFactors.mp hp
  have h1 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp0.pos)
  have h3 : 0 ≤ if p ∈ excess t 384 then fee t p else 0 := by
    split
    · rename_i he; exact log_scale ht le_rfl he
    · exact le_rfl
  unfold badOrder
  split
  · rename_i hc
    have hi : Inert p := ⟨hp0,by unfold chi at hc;split_ifs at hc; omega⟩
    obtain ⟨h4,h5⟩ := h p (Nat.mem_primeFactors.mpr ⟨hp0,hd,hm⟩) hi
    by_cases hle : p ≤ t^384
    · have he := excess_spec.mpr ⟨hle,hi,h5,h4⟩
      have h6 : 1 ≤ m.factorization p := (hp0.pow_dvd_iff_le_factorization hm).mp (by simpa)
      have h7 := (hp0.pow_dvd_iff_le_factorization hm).not.mp (hr p he)
      rw [if_pos he,show m.factorization p = 1 by omega,Nat.cast_one,one_mul,fee]
      linarith
    · have h4 := Real.log_le_log (by positivity : (0:ℝ) < (t:ℝ)^384)
        (show (t:ℝ)^384 ≤ p by exact_mod_cast le_of_not_ge hle)
      rw [Real.log_pow] at h4
      norm_num at h4
      apply le_add_of_le_of_nonneg _ h3
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
  · push_cast; positivity


lemma order_six {n i t m : ℕ} (ht : 1 < t) (hm : 0 < m) (hle : m ≤ t^1825)
    (he : shift n (i+1) = m)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^40 < p ∧ 5 < p)
    (hr : ∀ p ∈ excess t 384, ¬p^2 ∣ m) (hh : charge n t i < 81/25) :
    badCount m ≤ 6 := by
  have hb := sum_le_sum (s := m.primeFactors) fun p hp => local_tax ht h hr hp
  rw [sum_add_distrib,←sum_div,log_factorization hm,←Nat.cast_sum,←badCount,←sum_filter] at hb
  have h1 : m.primeFactors.filter (fun p => p ∈ excess t 384) ⊆
      (excess t 384).filter (fun p : ℕ => (p:ℤ) ∣ shift n (i+1)) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hb,?_⟩
    rw [he]
    exact_mod_cast (Nat.mem_primeFactors.mp ha).2.1
  rw [charge,←sum_filter] at hh
  have hc := (sum_le_sum_of_subset_of_nonneg h1 (f := fee t)
    (fun p hp _ => log_scale ht le_rfl (mem_filter.mp hp).1)).trans_lt hh
  have h2 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h3 := Real.log_le_log (by positivity : 0 < (m:ℝ))
    (show (m:ℝ) ≤ (t:ℝ)^1825 by exact_mod_cast hle)
  rw [Real.log_pow] at h3
  push_cast at h3
  have h4 : log m/(384*log t) ≤ 1825/384 := by rw [div_le_iff₀ (by positivity)];linarith
  have h5 : badCount m < 8 := by exact_mod_cast (by linarith : (badCount m:ℝ) < 8)
  have h6 := shift_mod n (i+1)
  obtain ⟨v,hv⟩ := bad_even (show m%8 = 1 by omega)
  omega

lemma good_six {n t i a : ℕ} (ht : 1 < t)
    (hn : extent t ^ 4 < n) (hu : 8*n+1 ≤ t^1825)
    (hi : i ∈ screened n t a \ repeats n t) (hz : (shift n (i+1) : ZMod 5) ≠ 0) :
    badCount (shift n (i+1)).toNat ≤ 6 := by
  let m := (shift n (i+1)).toNat
  obtain ⟨hi,hr⟩ := mem_sdiff.mp hi
  obtain ⟨hs,hh⟩ := mem_filter.mp hi
  obtain ⟨hX,_,ha⟩ := mem_survivors.mp hs
  have hm := positive_window hn hX
  have he : shift n (i+1) = m := by unfold m;omega
  have hl : m ≤ t^1825 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  apply order_six ht (by unfold m;omega : 0 < m) hl he _ _ hh
  · intro p hp hpi
    have hd : (p:ℤ) ∣ shift n (i+1) := by rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
    have hx := outside ha hz hpi hd
    have hp5 : 5 ≤ p := by obtain ⟨_,h⟩ := hpi;omega
    refine ⟨hx,lt_of_le_of_ne hp5 ?_⟩
    intro e
    rw [←e] at hd
    exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
  · intro p hp hd
    apply hr
    refine mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr hX,?_⟩⟩
    rw [he]
    exact_mod_cast hd

lemma volume_uniform {t : ℕ} (ht : 200000 ≤ t) (hl : (160*log t)^40 ≤ t) (n : ℕ) :
    (t:ℝ)^455 ≤ volume n t := by
  have hb : 7 ≤ t^40 := (show 7 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)
  have hw := window_small hb
  have hd := density_pos (small_admissible (t^40)) n
  have hw0 : 0 ≤ weight (t^40) (small (t^40)) := by
    linarith [(weight_bounds hw).1,log_large hb]
  have h := (weighted_density n hw).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 (weight_bounds hw).2 40) hd.le)
  rw [Nat.cast_pow,Real.log_pow] at h
  push_cast at h
  rw [show (4:ℝ)*(40*log t) = 160*log t by ring] at h
  have h1 := h.trans (mul_le_mul_of_nonneg_left hl hd.le)
  apply (le_mul_of_one_le_right (by positivity : 0 ≤ (t:ℝ)^455) h1).trans_eq
  rw [volume,extent,Nat.cast_mul,Nat.cast_pow]; push_cast;ring

lemma abundant {t : ℕ} (ht : 200000 ≤ t) (hl : 166000 ≤ log t)
    (hs : margin t) (hg : (160*log t)^40 ≤ t)
    {n : ℕ} (hn : n < t^2020) (a : ℕ) :
    t^454 + 1 ≤ (screened n t a \ repeats n t).card := by
  have hu := (mul_le_mul_of_nonneg_left (volume_uniform ht hg n)
    (by norm_num : (0:ℝ) ≤ 2/1000)).trans (retained (by omega) hl hs n a)
  have hh : 3*t^454 ≤ (screened n t a).card := by
    have h : (200000:ℝ) ≤ t := by exact_mod_cast ht
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t:ℝ)^454)
    have : (3:ℝ)*(t:ℝ)^454 ≤ (screened n t a).card := by linarith
    exact_mod_cast this
  have h1 := repeat_bound ht hn
  have h2 := card_le_card (inter_subset_right (s₁ := screened n t a) (s₂ := repeats n t))
  have h3 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := screened n t a) (s₂ := repeats n t))
  rw [show screened n t a \ (screened n t a ∩ repeats n t) = screened n t a \ repeats n t by ext; simp] at h3
  have := pow_pos (by omega : 0 < t) 454
  omega

def brief_list (n t i : ℕ) :=
  i < extent t ∧ Avoids n (small (t^40)) i ∧ ¬ (5:ℤ) ∣ shift n (i+1) ∧
  (¬ ∃ u : ℤ, shift n (i+1) = u^2) ∧
  badCount (shift n (i+1)).toNat ≤ 6 ∧
  (∀ p ∈ excess t 384, ¬ (p:ℤ)^2 ∣ shift n (i+1)) ∧
  (PairAt n (t^40) i ∨ ∃ v, Represents n v ∧ v.1 = i+1)

theorem six_inert : ∀ᶠ n : ℕ in atTop, ∃ t ≥ 200000, range_for n t ∧
    ∃ S : Finset ℕ, t^454+1 ≤ S.card ∧ ∀ i ∈ S, brief_list n t i := by
  have hl : Tendsto (fun t : ℕ => log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk⟩ := eventually_atTop.mp (((eventually_ge_atTop 200000).and
    (hl.eventually (eventually_ge_atTop 166000))).and
    ((margin_large).and (scaled_log 160 40)))
  filter_upwards [covering k] with n hn
  obtain ⟨t,ht,hx,hu⟩ := hn
  obtain ⟨⟨ht0,hl⟩,hs,hg⟩ := hk t ht
  have hn' : n < t^2020 := lt_of_lt_of_le (by omega : n < t^1825)
    (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨a,ha⟩ := choose_progression n
  refine ⟨t,ht0,⟨hx,hu⟩,_,abundant ht0 hl hs hg hn' a,fun i hi => ?_⟩
  obtain ⟨h1,h2,h3⟩ := mem_survivors.mp (mem_filter.mp (mem_sdiff.mp hi).1).1
  obtain ⟨hz,hu'⟩ := ha i h2
  refine ⟨h1,h3,fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h),?_,
    good_six (by omega) hx hu hi hz,?_,pair_or_rep (positive_window hx h1) h3 hz hu'⟩
  · rintro ⟨u,he⟩
    exact hu' u (by rw [he];push_cast;rfl)
  · intro p hp hd
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr h1,by
      push_cast;exact hd⟩⟩)

theorem six_obstruction : ∀ᶠ n : ℕ in atTop, ¬ DoubleRep n →
    ∃ t ≥ 200000, range_for n t ∧ ∃ S : Finset ℕ, t^454 ≤ S.card ∧
      ∀ i ∈ S, brief_list n t i ∧ PairAt n (t^40) i := by
  classical
  filter_upwards [six_inert] with n hn
  intro hf
  obtain ⟨t,ht,hr,S,hS,hs⟩ := hn
  let U := S.filter fun i => ¬ PairAt n (t^40) i
  have good (i : ℕ) (hi : i ∈ U) : ∃ v, Represents n v ∧ v.1 = i+1 := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact (hs i h1).2.2.2.2.2.2.resolve_left h2
  have hU : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hu,eu⟩ := good i hi
    obtain ⟨v,hv,ev⟩ := good j hj
    have e : u = v := by by_contra ne; exact hf ⟨u,v,hu,hv,ne⟩
    rw [e,ev] at eu
    omega
  refine ⟨t,ht,hr,S.filter (PairAt n (t^40)),?_,fun i hi =>
    ⟨hs i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩⟩
  have h : (S.filter (PairAt n (t^40))).card + U.card = S.card := card_filter_add_card_filter_not ..
  omega

end
end A270706.Grid
