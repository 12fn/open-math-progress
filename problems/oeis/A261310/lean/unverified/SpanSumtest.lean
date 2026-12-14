import DigitCount
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

variable {b n D R H s p U : ℕ} {S : Finset ℕ}

theorem common_span (hs : spans b n (fun _ => D)) {i j : ℕ}
    (hi : i ∈ events b n) (hj : j ∈ events b n) (hp : 1 < p)
    (h₁ : p ∣ g i) (h₂ : p ∣ g j) : j ≤ i+D := by
  have hd := (Nat.minFac_dvd p).trans h₁
  have hv : p.minFac ∈ bases b n :=
    mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hp.ne',hd,(g_positive i).ne'⟩⟩
  exact hs _ hv _ hi _ hj hd ((Nat.minFac_dvd p).trans h₂)

theorem weighted_span (hs : spans b n (fun _ => D)) (he : S ⊆ events b n)
    (hp : 1 < p) (hf : ∀ i ∈ S, p ∣ g i)
    (f : ℕ → ℕ) (hu : ∀ i ∈ S, f i ≤ p ∧ f i ≤ U) :
    ∑ i ∈ S, f i ≤ D+U := by
  have hh : ∑ i ∈ S, f i ≤ ∑ _i ∈ S, min p U :=
    sum_le_sum fun i hi => le_min (hu i hi).1 (hu i hi).2
  apply hh.trans
  rw [sum_const,smul_eq_mul]
  by_cases ht : S.card = 0
  · rw [ht,zero_mul];omega
  obtain ⟨i,hi,j,hj,_,hg⟩ := spread (R:=p) id (S:=S)
    (show S.card-1 < S.card by omega)
    (fun i hi j hj => spacing_dvd (hf i hi) (hf j hj))
  simp only [id_eq] at hg
  have := common_span hs (he hi) (he hj) hp (hf i hi) (hf j hj)
  have hm := Nat.mul_le_mul_left (S.card-1) (min_le_left p U)
  rw [show S.card=S.card-1+1 by omega,Nat.succ_mul]
  omega

theorem small_size_span (hs : spans b n (fun _ => D))
    (he : S ⊆ events b n) (hu : ∀ i ∈ S, g i ≤ U) :
    ∑ i ∈ S, g i ≤ (S.image g).card*(D+U) := by
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=S.image g) (g:=g)
    (fun i hi => mem_image_of_mem _ hi) g]
  refine le_trans (b:=∑ _p ∈ S.image g, (D+U)) ?_ ?_
  · apply sum_le_sum
    intro r hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    exact weighted_span hs ((filter_subset _ _).trans he) (mem_events.mp (he hj)).2
      (fun i hi => dvd_of_eq (mem_filter.mp hi).2.symm) _
      (fun i hi => ⟨(mem_filter.mp hi).2.le,hu i (mem_filter.mp hi).1⟩)
  · rw [sum_const,smul_eq_mul]


def digitExceptions (b n D R s : ℕ) := singled b n (fun _ => D) ∪
  ((regularTimes b n D).filter (fun i => D*R^s < g i))

theorem digit_counts (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s) :
    (digitExceptions b n D R s).card ≤ s+H^s ∧
    kept (digitExceptions b n D R s) b n ≤ (H*R)^s*(D+D*R^s) := by
  constructor
  · exact (card_union_le _ _).trans (Nat.add_le_add ((singled_card hs).trans hb)
      (digit_large_count hs hd hh hr hb))
  rw [kept_complement]
  let V := events b n \ digitExceptions b n D R s
  have hv : V ⊆ regularTimes b n D := by
    intro i hi
    obtain ⟨he,hf⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨he,fun hi' => hf (mem_union_left _ hi')⟩
  have hu (i) (hi : i ∈ V) : g i ≤ D*R^s := by
    by_contra! hg
    exact (mem_sdiff.mp hi).2 (mem_union_right _ (mem_filter.mpr ⟨hv hi,hg⟩))
  have ha := (card_le_card (image_mono (f:=g) hv)).trans (size_kinds hd hh hr hb)
  exact (small_size_span hs sdiff_subset hu).trans (Nat.mul_le_mul_right _ ha)

end ZeroSpacing

