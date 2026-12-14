import TrioCount
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Cycle

variable {b n : ℕ} (h : Cycle b n)
include h

theorem all_bases {L : ℕ} (hs : shortRuns b n (usesPrimes (bases b n)) L) :
    K b n < L := by
  have hh := hs (b+1) n (by omega) h.lt le_rfl (fun i hi hi' hg =>
    uses_bases (mem_events.mpr ⟨⟨hi,hi'⟩,hg⟩))
  have := jmono (show b+1 ≤ n from h.lt)
  unfold K
  omega

theorem support_three (hc : ¬(X n).Prime) : 3 ≤ (bases b n).card := by
  by_contra! hl
  have := h.all_bases (h.two_primes (S:=bases b n) (by omega))
  have := h.jumps467 hc
  omega

theorem three_small (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    2^30 ≤ K b n ∧ ∀ p ∈ bases b n, p < 2^153 := by
  have hk : 2^30 ≤ K b n := by
    by_contra! hk
    have := h.support_four hc (by omega)
    omega
  refine ⟨hk,?_⟩
  intro p hp
  by_contra! hh
  let r := (bases b n).max' ⟨p,hp⟩
  have hr : r ∈ bases b n := max'_mem _ _
  have hi : Trio.Frame ((bases b n).erase r) r := by
    refine ⟨(bases_prime hr).1,hh.trans (le_max' _ p hp),?_,?_⟩
    · rw [card_erase_of_mem hr];omega
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    exact ⟨(bases_prime hq).1,lt_of_le_of_ne (le_max' _ _ hq) hne⟩
  have hv := Trio.three_runs hi h
  rw [insert_erase hr] at hv
  have ht := h.all_bases hv
  exact hk.not_gt (ht.trans_le (by decide))

end ZeroSpacing.Cycle
