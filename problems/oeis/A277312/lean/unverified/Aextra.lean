import Achain
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma missing_prefix (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) (K : ℝ) :
    ∃ U : ℕ, 3 ≤ U ∧ ∀ S : Finset ℕ, Independent S →
      mass S + K < mass (S ∪ oddBlock U) := by
  obtain ⟨C,hC⟩ := multi_independent_bound hf
  obtain ⟨U,hU,he,hu⟩ := ((oddBlock_large (C+K)).and
    ((log_error (c:=1) (by norm_num) 0).and (eventually_ge_atTop 3))).exists
  refine ⟨U,hu,?_⟩
  have hl := Real.log_pos (show (1:ℝ) < U by exact_mod_cast (show 1 < U by omega))
  have hb : front U ≤ U := by
    unfold front
    linarith [Real.log_le_sub_one_of_pos hl]
  intro S hi
  have h := hC U hu (S ∩ oddBlock U) (hi.subset inter_subset_left) (by
    intro p hp
    exact (oddBlock_mem (by omega : 1 ≤ U) (mem_inter.mp hp).2).2.2)
  have hadd : mass (S ∪ oddBlock U) + mass (S ∩ oddBlock U) =
      mass S + mass (oddBlock U) := sum_union_inter ..
  linarith only [hU,hb,h,hadd]

lemma shifted_block (hf : {n : ℕ | 1 ≤ n ∧ a n = prime n ^ 2}.Finite) (D : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset ℕ, Independent S → (∀ p ∈ S, scale p ≤ R) →
      front R - D < mass S → mass (S.filter (fun p => scale p = R)) ≤ 1/(R:ℝ) := by
  obtain ⟨_,hb⟩ := witness_if_finite hf
  obtain ⟨U,hu,hU⟩ := missing_prefix hf (D + Real.log cost + expCost)
  filter_upwards [multi_block_prefix (oddBlock U) hb,eventually_ge_atTop U]
    with R hr hR S hi h hm
  apply hr S hi
  have hsub : S ∪ oddBlock U ⊆ Nat.primesLE (sizeR R) := by
    refine union_subset (hi.bounded h) ?_
    intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨hle.trans (size_mono (by omega)),hpr⟩
  apply lt_of_lt_of_le _ (mass_le_primeMass hsub (fun _ h => h))
  linarith only [hm,hU S hi]

#print axioms shifted_block
