import Eorder
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def bulk (f : ℕ → ℕ → ℕ → ℝ) (R Y : ℕ) :=
  (Icc 1 R).biUnion fun l => heavy (f R l) R Y

lemma saving_nine : Saving fun R => Real.exp 5 / (R:ℝ)^9 := by
  refine ⟨fun R => by positivity,fun C hc => ?_⟩
  let D := 14 * Real.exp 14
  filter_upwards [W_linear,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (C*D^7*Real.exp 5)),
    size_tendsto.eventually (eventually_ge_atTop 1)] with R hw hr hl hx
  have := W_pos hx
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  rw [← mul_div_assoc,div_le_one (by positivity)]
  calc
    _ ≤ C * (D*R)^7 * Real.exp 5 := by unfold D; gcongr
    _ = C*D^7*Real.exp 5*(R:ℝ)^7 := by ring
    _ ≤ (R:ℝ)*(R:ℝ)^7 := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hr' (by decide)

lemma bulk_light (f : ℕ → ℕ → ℕ → ℝ) :
    Light fun R Y => anyCover Y (levelR R) (bulk f R Y) := by
  apply cover_light (A:=bulk f) _ saving_nine
  · filter_upwards [log_size_top.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1]
      with R hl hr Y hy
    have h1 := mass_biUnion_le (Icc 1 R) (fun l => heavy (f R l) R Y)
    have h2 := sum_le_sum (s:=Icc 1 R) (fun l _ => heavy_mass hr hy hl (f R l))
    unfold mass at h1
    simp only [one_div] at h1
    refine h1.trans (h2.trans ?_)
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact le_of_eq (by field_simp)
  · intro R Y m hm
    obtain ⟨l,_,h⟩ := mem_biUnion.mp hm
    exact (mem_filter.mp h).1

theorem uniform_additive (f : ℕ → ℕ → ℕ → ℝ) (hf : ∀ R l q, f R l q ≤ 1) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → ∀ l ∈ Icc 1 R,
      ∑ q ∈ k.primeFactors, f R l q ≤ drift R (f R l) + 10 * Real.log R + 1 := by
  have hs := (smooth_light.image (fun k => k - carmichael k)).union (bulk_light f)
  refine ⟨_,hs,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hpr he Y h2p hy hout k hk hkp l hl
  rw [mem_union,not_or] at hout
  let V := levelR R
  have hV := level_ge R
  have hvp := scale_prime he hr
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hpr (by omega) hk hkp
  have hkl := two_lam_lt (by omega) ho hsq hn
  have hx : k ≤ Y := by omega
  have hq : ∃ q ∈ k.primeFactors, V^1000 < q := by
    by_contra! h
    apply hout.1
    apply mem_image.mpr
    exact ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,hsq,
      fun q hq => Nat.mem_primesLE.mpr ⟨h q hq,Nat.prime_of_mem_primeFactors hq⟩⟩,hkp⟩
  by_contra! hc
  apply hout.2
  refine anyCover_mem_prime hV hpr hvp hpk hx hsq hkp hn hq ?_
  intro m hm hs' hd hmul q hprq heq
  refine mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le
    (pow_pos (show 0 < V by unfold V; omega) 1000)).mpr hmul⟩,hs',?_⟩⟩
  rw [heq] at hsq
  rw [heq,Nat.primeFactors_mul hs'.ne_zero hprq.ne_zero,
    sum_union (Nat.coprime_of_squarefree_mul hsq).disjoint_primeFactors,
    hprq.primeFactors,sum_singleton] at hc
  linarith only [hc,hf R l q]
#print axioms uniform_additive
end OMA.A277312
