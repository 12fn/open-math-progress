import SingleDigit
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

variable {b n D R H s i j : ℕ}

theorem uses_bases (hi : i ∈ events b n) : usesPrimes (bases b n) (g i) :=
  fun p hp hd => mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
    ⟨hp,hd,(g_positive i).ne'⟩⟩

namespace Cycle
variable (h : Cycle b n)
include h

theorem omit_large (hi : i ∈ events b n) (hl : 11*B b ≤ g i) :
    ∃ p ∈ bases b n, usesPrimes ((bases b n).erase p) (g i) := by
  obtain ⟨⟨hb,hn⟩,_⟩ := mem_events.mp hi
  obtain ⟨hp,he⟩ := h.previous_candidate hb hn.le
  rcases hp with hp|hp
  · have := h.first_ratio hi hp
    have := h.wait_root hi
    omega
  have hh := (mem_events.mp hp).2
  exact ⟨_,uses_bases hp _ (Nat.minFac_prime hh.ne') (Nat.minFac_dvd _),
    Word.erase_middle (h.neighbors_coprime hp he) (uses_bases hi)⟩

theorem fewer_nonfirst (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s+2) (hu : 11*B b ≤ D*R^s) :
    (aboveSize b n (D*R^s)).card ≤ (s+2)*(H^s+1) := by
  let A := aboveSize b n (D*R^s)
  let V := singled b n (fun _ => D)
  let F := bases b n
  classical
  let W := fun p => (A \ V).filter fun i => usesPrimes (F.erase p) (g i)
  have hv : V.card ≤ s+2 := (singled_card hs).trans hb
  have hq : A.card ≤ (A \ V).card + V.card := card_le_card_sdiff_add_card
  have he : A \ V ⊆ F.biUnion W := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_sdiff.mp hi).1
    obtain ⟨p,hp,hd⟩ := h.omit_large h₁ (hu.trans h₂.le)
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,hd⟩⟩
  have hw (p) (hp : p ∈ F) : (W p).card ≤ H^s := by
    apply fewer_count hs hd hh hr (erase_subset p F)
    · rw [card_erase_of_mem hp]; unfold F;omega
    intro i hi
    obtain ⟨ht,hi⟩ := mem_filter.mp hi
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ht
    exact ⟨mem_sdiff.mpr ⟨(mem_filter.mp ha).1,hn⟩,hi,(mem_filter.mp ha).2⟩
  have hm := (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum hw))
  rw [sum_const,smul_eq_mul] at hm
  rw [Nat.mul_add,mul_one]
  exact hq.trans (Nat.add_le_add (hm.trans (Nat.mul_le_mul_right _ hb)) hv)

end Cycle
end ZeroSpacing

