import R5co
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

theorem cover_by_gap (h : Located Y r n) (hr : Rich n r) :
    (lastSet n r).card ≤ ((lastSet n r).filter (Near n r)).card +
      ((lastSet n r).filter (Gap n r)).card + 1 := by
  obtain ⟨_,_,T,hT,hl,ha⟩ := hr
  apply hl.trans
  apply Nat.add_le_add_right
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  rcases split_pair h (ha i hi) with hv|hv
  · exact mem_union_left _ (mem_filter.mpr ⟨hT hi,hv⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hT hi,hv⟩)

def target (n r : ℕ) := (clean n (r^315) (r^209)).filter (fun i => ¬ Gap n r i)

theorem target_succeeds (h : Located Y r n) (hi : i ∈ target n r) :
    ∃ y, P n (point n i) y := by
  obtain ⟨hc,hg⟩ := mem_filter.mp hi
  obtain ⟨hl,ha⟩ := clean_spec.mp hc
  have hx : i ∈ lastSet n r := by
    refine clean_spec.mpr ⟨hl,fun p hp => ha p ?_⟩
    obtain ⟨hp,ht,hu⟩ := mem_primes.mp hp
    exact mem_primes.mpr ⟨hp,ht,hu.trans (Nat.pow_le_pow_right h.pos (by decide : 210 ≤ 315))⟩
  by_contra hf
  obtain ⟨p,hp,hd⟩ := (split_pair h (pair_of_miss h.fits hx (fourth h) hf)).resolve_right hg
  obtain ⟨hp,hp',ht,_⟩ := mem_pool.mp hp
  exact ha p (mem_primes.mpr ⟨hp,hp',ht⟩) hd

theorem target_sparse (h : Located Y r n) (hf : ¬GoalAt n) :
    (target n r).card ≤ 1 := by
  obtain ⟨T,hT,hl,ha⟩ := misses_subset (target n r) hf
  have he : T = ∅ := eq_empty_of_forall_notMem fun i hi => ha i hi (target_succeeds h (hT hi))
  simpa [he] using hl

end
end LastPair


end A262954
