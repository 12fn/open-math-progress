import PayNext
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w p q r d e D R H : ℕ} {S E W : Finset ℕ}

def cleanTimes (b n D : ℕ) (S E : Finset ℕ) := events b n \ omissions b n D S E

theorem span_all (ht : T b n ≤ D) : spans b n (fun _ => D) := by
  intro _ _ i hi j hj _ _
  have := (mem_events.mp hi).1
  have := (mem_events.mp hj).1
  unfold T at ht
  dsimp only;omega

theorem Cycle.paid_large (h : Cycle b n) (hs : S ⊆ bases b n) (ha : S.card ≤ s+2)
    (ht : T b n ≤ D) (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : D ≤ R^H)
    (hf : ∀ i ∈ events b n, i ∉ E → usesPrimes S (g i)) :
    ((cleanTimes b n D S E).filter (fun i => D*R^s < g i)).card ≤ S.card*H^s := by
  classical
  let U := (cleanTimes b n D S E).filter fun i => D*R^s < g i
  let V := fun p => U.filter fun i => usesPrimes (S.erase p) (g i)
  have hu : U ⊆ S.biUnion V := by
    intro i hi
    have he := mem_sdiff.mp (mem_filter.mp hi).1
    obtain ⟨_,p,hp,hx⟩ := h.paid_pair hf he.1 he.2
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,hx⟩⟩
  have hv (p : ℕ) (hp : p ∈ S) : (V p).card ≤ H^s := by
    apply fewer_count (span_all ht) hd hh hr ((erase_subset p S).trans hs)
    · rw [card_erase_of_mem hp];omega
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨he,hg⟩ := mem_filter.mp hi
    have hh := mem_sdiff.mp he
    exact ⟨(h.paid_pair hf hh.1 hh.2).1,hp,hg⟩
  have hh := (card_le_card hu).trans (card_biUnion_le.trans (sum_le_sum hv))
  rwa [sum_const,smul_eq_mul] at hh

theorem Cycle.paid_low (h : Cycle b n) (ha : S.card ≤ 3) (ht : T b n ≤ D)
    (hr : D ≤ 2^H) (hf : ∀ i ∈ events b n, i ∉ E → usesPrimes S (g i))
    (hw : W ⊆ cleanTimes b n D S E) (hb : ∀ i ∈ W, g i ≤ D*2) :
    ∑ i ∈ W, g i ≤ (1+3*(H+2))^2*(3*D) := by
  have hs : W ⊆ events b n := hw.trans sdiff_subset
  have hu : W.image g ⊆ Density.pairs S (H+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨he,hf'⟩ := mem_sdiff.mp (hw hi)
    obtain ⟨_,p,hp,hx⟩ := h.paid_pair hf he hf'
    have hm : (S.erase p).card ≤ 2 := by rw [card_erase_of_mem hp];omega
    obtain ⟨d,hd,hd',hle⟩ := Density.cover (mem_events.mp he).2 hx (erase_subset p _) hm
      (show D*2 ≤ 2^(H+1) by rw [pow_succ];exact Nat.mul_le_mul_right 2 hr)
    rw [min_eq_left (hb i hi)] at hle
    rwa [le_antisymm hle (Nat.le_of_dvd (g_positive i) hd')]
  have hc := (card_le_card hu).trans (Density.pairs_card S (H+1))
  have hv : (W.image g).card ≤ (1+3*(H+2))^2 :=
    hc.trans (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) _) 2)
  exact (small_size_span (span_all ht) hs hb).trans (Nat.mul_le_mul hv (by omega))

end ZeroSpacing
