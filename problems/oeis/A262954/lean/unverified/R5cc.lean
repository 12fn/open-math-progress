import R5cb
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

def Early (n r : ℕ) :=
  0.10*(setAt n r).card ≤ ∑ p ∈ pool (step r) (bridge r), errorAt n (step r) (r^209) p

def Late (n r : ℕ) :=
  (0.15:ℝ)*(setAt n r).card ≤ (lastSet n r).card ∧
  0.29*(lastSet n r).card ≤ ∑ p ∈ RootMoment.poolHalf n (bridge r),
    errorAt n (bridge r) (r^209) p ∧
  (lastSet n r).card ≤ count n r + 1 ∧
  ∃ T ⊆ lastSet n r, (lastSet n r).card ≤ T.card + 1 ∧
    ∀ i ∈ T, Pair n i (bridge r)

theorem survive (h : Located Y r n) (he : ¬Early n r) :
    (0.15:ℝ)*(setAt n r).card ≤ (lastSet n r).card := by
  rw [Early,sum_error] at he
  have hh := mul_le_mul_of_nonneg_left (bridge_budget h)
    (Nat.cast_nonneg (α:=ℝ) (setAt n r).card)
  unfold setAt lastSet at *
  linarith only [card_step (climbs h) n (r^209),hh,he]

theorem late (h : Located Y r n) (hf : ¬GoalAt n) (he : ¬Early n r) : Late n r := by
  have hs := survive h he
  have ht : ((lastSet n r).card:ℝ) - 1 ≤
      total n (bridge r) (r^209) (RootMoment.poolHalf n (bridge r)) :=
    RootMoment.half_lower h.fits hf _
  obtain ⟨T,hT,ha,hb⟩ := misses_subset (lastSet n r) hf
  refine ⟨hs,?_,?_,T,hT,ha,fun i hi => pair_of_miss h.fits (hT hi) (fourth h) (hb i hi)⟩
  · rw [sum_error]
    have hh := mul_le_mul_of_nonneg_left (last_budget h)
      (Nat.cast_nonneg (α:=ℝ) (lastSet n r).card)
    change _ ≤ _ - ((lastSet n r).card:ℝ) * _
    linarith only [ht,hs,hh,h.enough]
  rw [count_eq h,sub_le_iff_le_add] at ht
  exact_mod_cast ht

theorem alternatives : ∃ J, ∀ n ≥ J, ¬GoalAt n →
    ∃ r, base r ≤ n ∧ n < base (r+1) ∧
    0.01*↑(r^209:ℕ)*volume n (step r) ≤ (setAt n r).card ∧
    (Early n r ∨ Late n r) := by
  obtain ⟨Y,J,hJ⟩ := Linear.locate
  refine ⟨J,fun n hn hf => ?_⟩
  obtain ⟨r,h⟩ := hJ n hn
  exact ⟨r,h.fits,h.below,h.size,or_iff_not_imp_left.mpr (late h hf)⟩

end
end LastPair


end A262954
