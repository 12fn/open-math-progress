import OuterOmit
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

variable {m k U : ℕ}

theorem outer_kept (ht : T b n ≤ D) (hd : 1 ≤ D) (hk : 1 ≤ k) (hr : D ≤ 2^k)
    (ha : S.card ≤ s) :
    kept (outerOmit b n S w D U) b n ≤ outerMass b n S w + (2*k)^s*(D+U) := by
  let L := events b n \ outerOmit b n S w D U
  let V := uncovered b n S
  rw [kept_complement,←sum_inter_add_sum_sdiff L V g]
  apply Nat.add_le_add
  · apply le_trans _ (sum_le_sum_of_subset (f:=fun i => min (g i) w)
      (show L ∩ V ⊆ uncovered b n S from inter_subset_right))
    apply sum_le_sum
    intro i hi
    obtain ⟨hl,hv⟩ := mem_inter.mp hi
    apply le_min le_rfl
    by_contra! hh
    exact (mem_sdiff.mp hl).2 (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv,hh⟩)))
  have hs (i : ℕ) (hi : i ∈ L \ V) :
      (i ∈ regularTimes b n D ∧ usesPrimes (S ∩ bases b n) (g i)) ∧ g i ≤ U := by
    obtain ⟨hl,hv⟩ := mem_sdiff.mp hi
    obtain ⟨he,ho⟩ := mem_sdiff.mp hl
    have hh := covered_regular he hv (D:=D) (fun h => ho (mem_union_left _ (mem_union_right _ h)))
    refine ⟨⟨hh,covered_inter he hv⟩,?_⟩
    by_contra! hu
    exact ho (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hh,hv⟩,hu⟩))
  exact (small_size_span (span_all ht) (sdiff_subset.trans sdiff_subset)
    (fun i hi => (hs i hi).2)).trans (Nat.mul_le_mul_right _ (restricted_kinds hd hk hr
      inter_subset_right ((card_le_card inter_subset_left).trans ha) (fun i hi => (hs i hi).1)))

theorem Cycle.outer_drop (h : Cycle b n) (hl : outerMass b n S w < m*w)
    (ht : T b n ≤ D) (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : D ≤ R^H)
    (hk : 1 ≤ k) (hb : D ≤ 2^k) (ha : S.card ≤ s+1) :
    X b < 2^(5*(max (m+s+H^s).sqrt 2+1)+1) *
      (20+11*D+(outerMass b n S w+(2*k)^(s+1)*(D+D*R^s))) := by
  have hh' := Nat.sqrt_le_sqrt (outer_omit_card hl ht hd hh hr ha)
  apply (h.precise_drop (outerOmit b n S w D (D*R^s))).trans_le
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 11 ht) _) (outer_kept ht hd hk hb ha)

end ZeroSpacing

