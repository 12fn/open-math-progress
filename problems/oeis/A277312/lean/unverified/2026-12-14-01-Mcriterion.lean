import Mgcd
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def TestAgreement (R p : ℕ) := ∀ u ∈ successful p, ∀ v ∈ successful p,
  let k := u * partner p u
  let l := v * partner p v
  k = l ∨ Real.log (k.gcd l) + divWidth R < (Real.log p + 1)/2

def Pattern (R p : ℕ) := TestAgreement R p ∧
  ∃ h ∈ sparseOffsets (1/4) p,
    let L := Real.log (Real.log p)
    |(Real.log p - Real.log h) - L*Real.log L| ≤ 1/4*L*Real.log L ∧
    Squarefree (p+h) ∧ Spaced R (p+h) ∧ (∃ U, GridPool R (p+h) U) ∧
    ∀ S ⊆ (p+h).primeFactors, S.card = R/1000 →
      peers R ≤ (earlier (peers R) p h S).card

theorem pattern_regular :
    Regular fun R p => (∃ k < p^2, k - carmichael k = p) → Pattern R p := by
  apply (spaced_regular.and (grid_regular.and (neighbors_regular.and
    ((sparse_mem (ε:=1/4) (by norm_num)).and (gap_normal (ε:=1/4) (by norm_num)))))).imp
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hs h hW
  have h2 := (level_ge R).trans_lt (scale_prime hs hr)
  constructor
  · intro u hu v hv
    obtain ⟨_,_,hk,he⟩ := success_sound hu
    obtain ⟨_,_,hl,hf⟩ := success_sound hv
    exact or_iff_not_imp_left.mpr fun hn =>
      gcd_small hp h2 hk he (h.1 _ hk he) hl hf (h.1 _ hl hf) hn
  obtain ⟨k,hk,he⟩ := hW
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp h2.ne' hk he
  have hg : k-p = carmichael k := by omega
  have heq : p+(k-p) = k := by omega
  refine ⟨k-p,h.2.2.2.1 k hk he,h.2.2.2.2 k hk he,?_⟩
  rw [heq]
  refine ⟨hsq,h.1 k hk he,h.2.1 k hk he,?_⟩
  intro S hS hc
  refine (h.2.2.1 k hk he S hS hc).trans (card_le_card ?_)
  intro u hu
  obtain ⟨hu,hu',hb,hv,hφ,hLam,hh⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hu'⟩,?_⟩
  rw [heq,hg]
  exact ⟨hb,hv,hφ,hLam,hh⟩

theorem main_of_pattern (h : ¬ Regular Pattern) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨N,hN⟩ := witness_if_finite hf
  apply h
  apply pattern_regular.imp
  filter_upwards [eventually_ge_atTop 1,level_tendsto.eventually (eventually_ge_atTop N)]
    with R hr hn p hp hs hh
  exact hh (hN p (hn.trans_lt (scale_prime hs hr)) hp)
#print axioms main_of_pattern
end OMA.A277312
