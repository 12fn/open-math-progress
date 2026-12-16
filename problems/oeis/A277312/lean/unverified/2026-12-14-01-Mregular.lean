import Msplit
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


theorem separated_regular {c : ℝ} (hc : 1/3 ≤ c) (hc' : c ≤ 2/3) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      ∀ d : ℕ, d ∣ k → (R:ℝ)^2 < |Real.log d - c * Real.log k| := by
  classical
  obtain ⟨s,hs,ha⟩ := omega_normal (ε:=1/10) (by norm_num)
  have hl := (balanced_light (fun _ Y => c * Real.log Y)).union
    (balanced_light (fun _ Y => (1-c) * Real.log Y))
  refine ⟨_,hs.union ((smooth_light.image (fun k => k - carmichael k)).union
    (tinyOutputs_light.union hl)),?_⟩
  filter_upwards [ha,eventually_ge_atTop 2,scale_poly (C:=10000) (by norm_num)]
    with R hw hr hx p hp hsc Y hY hy hout k hk hkp d hd
  simp only [mem_union,not_or] at hout
  have hv := level_ge R
  have hvp := scale_prime hsc (show 1 ≤ R by omega)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp (by omega) hk hkp
  have hlt := two_lam_lt (by omega) ho hsq hn
  have hle : k ≤ Y := by omega
  have hq : ∃ q ∈ k.primeFactors, levelR R^1000 < q := by
    by_contra! h
    exact hout.2.1 (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩,hsq,
      fun q hq => Nat.mem_primesLE.mpr ⟨h q hq,Nat.prime_of_mem_primeFactors hq⟩⟩,hkp⟩)
  have hc0 := cap_omega (by omega : 2 < p) hsc (hw p hp hsc Y hY hy hout.1 k hk hkp)
  by_contra! hb
  refine no_union_cover hout.2.2.2 (anyCover_mem_prime hv hp hvp hpk hle hsq hkp hn hq ?_)
  intro m hm hs' hm' hmul q hpq he
  have hi : m ∈ Icc 3 (Y / levelR R ^ 1000) := mem_Icc.mpr ⟨hm,
    (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < levelR R) _)).mpr hmul⟩
  have hcap : (2:ℝ)^m.primeFactors.card ≤ Dcap R :=
    (pow_le_pow_right₀ (by norm_num) (card_le_card
      (Nat.primeFactors_mono hm' hsq.ne_zero))).trans hc0
  rcases split_band (by omega : 0 < k) hpq he hd hb with hh|⟨hh,hh'⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hi,hs',hcap,d,hh,
      band_size hc hc' hr hsc hx hpk hout.2.2.1 hle hY hb⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hi,hs',hcap,k/d,hh,
      band_size (by linarith) (by linarith) hr hsc hx hpk hout.2.2.1 hle hY hh'⟩)
#print axioms separated_regular
end OMA.A277312
