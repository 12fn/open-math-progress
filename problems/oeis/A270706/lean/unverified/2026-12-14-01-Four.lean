import Conditional
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open Sift (badCount badOrder bad_even log_factorization)
open OMA.S_oeis_a270706
lemma order_four {n i t m : ℕ} (ht : 1 < t) (hm : 0 < m) (hle : m ≤ t^1825)
    (he : shift n (i+1) = m)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^40 < p ∧ 5 < p)
    (hr : ∀ p ∈ excess t 384, ¬p^2 ∣ m) (hh : charge n t i < 31/25) :
    badCount m ≤ 4 := by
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
  have h5 : badCount m < 6 := by exact_mod_cast (by linarith : (badCount m:ℝ) < 6)
  have h6 := shift_mod n (i+1)
  obtain ⟨v,hv⟩ := bad_even (show m%8 = 1 by omega)
  omega

lemma good_four {n t i a : ℕ} (ht : 1 < t)
    (hn : extent t ^ 4 < n) (hu : 8*n+1 ≤ t^1825)
    (hi : i ∈ filtered n t a \ repeats n t) (hz : (shift n (i+1) : ZMod 5) ≠ 0) :
    badCount (shift n (i+1)).toNat ≤ 4 := by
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
  apply order_four ht (by unfold m;omega : 0 < m) hl he _ _ hh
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

lemma abundant_four {t : ℕ} (ht : 200000 ≤ t) (hl : 166000 ≤ log t)
    (hs : margin t) (hg : (160*log t)^40 ≤ t)
    {n : ℕ} (hn : n < t^2020) (a : ℕ) (hq : quiet t n) :
    t^454 + 1 ≤ (filtered n t a \ repeats n t).card := by
  have hu := (mul_le_mul_of_nonneg_left (volume_uniform ht hg n)
    (by norm_num : (0:ℝ) ≤ 2/1000)).trans (retained_four (by omega) hl hs a hq)
  have hh : 3*t^454 ≤ (filtered n t a).card := by
    have h : (200000:ℝ) ≤ t := by exact_mod_cast ht
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t:ℝ)^454)
    have : (3:ℝ)*(t:ℝ)^454 ≤ (filtered n t a).card := by linarith
    exact_mod_cast this
  have h1 := repeat_bound ht hn
  have h2 := card_le_card (inter_subset_right (s₁ := filtered n t a) (s₂ := repeats n t))
  have h3 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := filtered n t a) (s₂ := repeats n t))
  rw [show filtered n t a \ (filtered n t a ∩ repeats n t) = filtered n t a \ repeats n t by ext; simp] at h3
  have := pow_pos (by omega : 0 < t) 454
  omega

def four_list (n t i : ℕ) :=
  i < extent t ∧ Avoids n (small (t^40)) i ∧ ¬ (5:ℤ) ∣ shift n (i+1) ∧
  (¬ ∃ u : ℤ, shift n (i+1) = u^2) ∧
  badCount (shift n (i+1)).toNat ≤ 4 ∧
  (∀ p ∈ excess t 384, ¬ (p:ℤ)^2 ∣ shift n (i+1)) ∧
  (PairAt n (t^40) i ∨ ∃ v, Represents n v ∧ v.1 = i+1)

def Four (n : ℕ) := ∃ t ≥ 200000, range_for n t ∧
    ∃ S : Finset ℕ, t^454+1 ≤ S.card ∧ ∀ i ∈ S, four_list n t i

theorem four_criterion : ∀ᶠ t : ℕ in atTop, ∀ n, range_for n t → quiet t n → Four n := by
  have hl : Tendsto (fun t : ℕ => log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 200000,hl.eventually (eventually_ge_atTop 166000),
    margin_large,scaled_log 160 40] with t ht0 hl hs hg
  rintro n ⟨hx,hu⟩ hq
  have hn' : n < t^2020 := lt_of_lt_of_le (by omega : n < t^1825)
    (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨a,ha⟩ := choose_progression n
  refine ⟨t,ht0,⟨hx,hu⟩,_,abundant_four ht0 hl hs hg hn' a hq,fun i hi => ?_⟩
  obtain ⟨h1,h2,h3⟩ := mem_survivors.mp (mem_filter.mp (mem_sdiff.mp hi).1).1
  obtain ⟨hz,hu'⟩ := ha i h2
  refine ⟨h1,h3,fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h),?_,
    good_four (by omega) hx hu hi hz,?_,pair_or_rep (positive_window hx h1) h3 hz hu'⟩
  · rintro ⟨u,he⟩
    exact hu' u (by rw [he];push_cast;rfl)
  · intro p hp hd
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr h1,by
      push_cast;exact hd⟩⟩)

end
end A270706.Grid
