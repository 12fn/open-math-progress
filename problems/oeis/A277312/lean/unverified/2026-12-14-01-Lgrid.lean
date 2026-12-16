import Lrectangle
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def GridPool (R k : ℕ) (U : Finset ℕ) : Prop :=
  SwapPool R k U ∧ ∀ S ⊆ U, S.card = parcelN →
    ∀ T ⊆ U, T.card = parcelN → Disjoint S T →
      Rectangle (k / (parcel S * parcel T)) (parcel S) (parcel T)

theorem grid_regular :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → ∃ U, GridPool R k U := by
  apply (swap_regular.and rectangle_regular).imp_all
  intro R p _ _ h k hk he
  obtain ⟨U,hU⟩ := h.1 k hk he
  refine ⟨U,hU,fun S hs hc T ht hd hst => ?_⟩
  have hs' := hs.trans hU.1.1
  have ht' := ht.trans hU.1.1
  have hv : (parcel S).primeFactors = S :=
    Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors (hs' hq))
  have hw : (parcel T).primeFactors = T :=
    Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors (ht' hq))
  have hmul : parcel S * parcel T ∣ k := by
    rw [parcel,parcel,← prod_union hst]
    exact parcel_dvd (union_subset hs' ht')
  exact h.2 k hk he _ _ _ (by rw [mul_assoc,Nat.div_mul_cancel hmul])
    (by rwa [hv]) (by rwa [hw]) (hU.1.2.2 S hs hc).2 (hU.1.2.2 T ht hd).2

def HasGrid (R p : ℕ) : Prop := HasHistory R p ∧
  ∃ h ∈ sparseOffsets (1/4) p, Squarefree (p+h) ∧ ∃ U, GridPool R (p+h) U

theorem has_grid_regular :
    Regular fun R p => (∃ k < p^2, k - carmichael k = p) → HasGrid R p := by
  apply (history_regular.and (grid_regular.and (sparse_mem (ε:=1/4) (by norm_num)))).imp
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hs h hW
  refine ⟨h.1 hW,?_⟩
  obtain ⟨k,hk,he⟩ := hW
  have h2 := (level_ge R).trans_lt (scale_prime hs hr)
  obtain ⟨hpk,_,hsq,_⟩ := witness_shape hp h2.ne' hk he
  refine ⟨k-p,h.2.2 k hk he,?_⟩
  rw [show p+(k-p) = k by omega]
  exact ⟨hsq,h.2.1 k hk he⟩

theorem main_of_grid
    (h : ¬ Summable (weightOn fun p => ¬ HasGrid (scale p) p)) :
    {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Infinite := by
  by_contra hf
  rw [Set.not_infinite] at hf
  obtain ⟨N,hN⟩ := witness_if_finite hf
  obtain ⟨p,hpr,hh,hc,ha⟩ := (has_grid_regular.and (band_regular 0 0 0 N)).pick h
  exact hh (hc (hN p ha.1 hpr))
#print axioms main_of_grid
end OMA.A277312
