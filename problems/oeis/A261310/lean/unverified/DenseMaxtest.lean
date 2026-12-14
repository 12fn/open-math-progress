import DenseBlocks
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

open Density
namespace Cycle
variable (h : Cycle b n)
include h

theorem prefix_clock (hf : ∀ p ∈ bases b n, p ≤ r)
    (hv : v ≤ n) (ht : b < v) :
    ∀ i, b+1 ≤ i → i < v → 1 < g i → i ≤ b+1+K b v*r := by
  have hb : clockSum b v ≤ ∑ _i ∈ events b v, r := by
    apply sum_le_sum
    intro j hj
    obtain ⟨⟨hj,hj'⟩,hg⟩ := mem_events.mp hj
    have ha : j ∈ events b n := mem_events.mpr ⟨⟨hj,hj'.trans_le hv⟩,hg⟩
    exact hf _ (uses_bases ha _ (Nat.minFac_prime hg.ne') (Nat.minFac_dvd _))
  rw [sum_const,smul_eq_mul,card_events ht] at hb
  intro i hi hi' hg
  have := (h.clock_time hi (hi'.trans_le hv) hg).trans ((clock_mono b hi').trans hb)
  omega

set_option maxHeartbeats 800000 in
theorem three_max (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    ∀ p ∈ bases b n, p < 2^47 := by
  intro p hp
  by_contra! hh
  let r := (bases b n).max' ⟨p,hp⟩
  have hr : r ∈ bases b n := max'_mem _ _
  have hi : Density.Frame ((bases b n).erase r) r := by
    refine ⟨(bases_prime hr).1,hh.trans (le_max' _ p hp),?_,?_⟩
    · rw [card_erase_of_mem hr];omega
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    exact ⟨(bases_prime hq).1,lt_of_le_of_ne (le_max' _ _ hq) hne⟩
  obtain ⟨v,hv,hv',he⟩ := choose_jumps (h.three_huge hc hs) h.lt
  obtain ⟨l,hl,hl'⟩ := h.record (Nat.lt_succ_self b) hv hv'
  have hk : K b v = N := by unfold K N;omega
  have hw := h.record_word hl (Nat.lt_succ_self b) hv'
  have ht := h.passes_timing hl (Nat.lt_succ_self b) hv' (one_dvd _)
  have ha : ∀ x ∈ l, usesPrimes (bases b n) x := by
    intro x hx
    obtain ⟨i,hi,hit,hg,rfl⟩ := hl.mem hx
    exact uses_bases (mem_events.mpr ⟨⟨hi,hit.trans_le hv'⟩,hg⟩)
  have hg : N ≤ l.length := by rw [hl'];exact hk.ge
  have h₁ := hi.sparse hw ht (by unfold Trio.letters;rw [insert_erase hr];exact ha) hg
  have hf := h.prefix_clock (r:=r) (fun q hq => le_max' _ q hq) hv' hv
  rw [hk] at hf
  have hd : N*r ≤ 2^202 :=
    (Nat.mul_le_mul_left N ((h.three_small hc hs).2 r hr).le).trans (by decide)
  have h₂ := mass_span (v:=N*r) (m:=202) hl hw ((by decide : 2 ≤ N).trans hg) hf ha hs hd
  rw [show 1+3*(202+1)=610 by decide] at h₂
  exact h₁.not_ge h₂

end Cycle
end ZeroSpacing



