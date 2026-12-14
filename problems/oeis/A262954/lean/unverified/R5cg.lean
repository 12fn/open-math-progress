import R5cf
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

theorem stage_large (h : Setup Y r) (n : ℕ) :
    100000 ≤ ↑(r^209:ℕ)*volume n (lowerEnd r) := by
  have hp := B_pos (lowerEnd r)
  have hr : (1:ℝ) ≤ r := by exact_mod_cast h.rpos
  have hk : (100000:ℝ) ≤ r := by
    exact_mod_cast (show 100000 ≤ r by have := h.huge; omega)
  have hv := (le_self_pow₀ (B_ge _) (by decide : 2 ≠ 0)).trans h.square
  apply le_of_mul_le_mul_right _ hp
  rw [Nat.cast_pow,mul_assoc]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (volume_lower n (lowerEnd r)))
  apply (mul_le_mul hk hv hp.le (Nat.cast_nonneg _)).trans
  rw [← sq]
  exact pow_le_pow_right₀ hr (by decide)

def Sparse (n r : ℕ) :=
  0.008*↑(r^209:ℕ)*volume n (lowerEnd r) ≤ (lastSet n r).card ∧
  0.29*(lastSet n r).card ≤ ∑ p ∈ RootMoment.poolHalf n (bridge r),
    errorAt n (bridge r) (r^209) p ∧
  (lastSet n r).card ≤ count n r + 1 ∧
  ∃ T ⊆ lastSet n r, (lastSet n r).card ≤ T.card + 1 ∧
    ∀ i ∈ T, Pair n i (bridge r)

theorem final_part (h : Setup Y r) (hg : Lower Y (lowerEnd r) G) (hm : Located Z r n)
    (hf : ¬GoalAt n) (hl : ¬Low G r n) (he : ¬Narrow r n) : Sparse n r := by
  have hs : 0.008*↑(r^209:ℕ)*volume n (lowerEnd r) ≤ (lastSet n r).card := by
    linarith only [stage_size h hg hm.fits hl,goes_on h he]
  have ht : ((lastSet n r).card:ℝ) - 1 ≤
      total n (bridge r) (r^209) (RootMoment.poolHalf n (bridge r)) :=
    RootMoment.half_lower hm.fits hf _
  obtain ⟨T,hT,ha,hb⟩ := misses_subset (lastSet n r) hf
  refine ⟨hs,?_,?_,T,hT,ha,fun i hi => pair_of_miss hm.fits (hT hi) (fourth hm) (hb i hi)⟩
  · rw [sum_error]
    have hh := mul_le_mul_of_nonneg_left (last_budget hm)
      (Nat.cast_nonneg (α:=ℝ) (lastSet n r).card)
    change _ ≤ _ - ((lastSet n r).card:ℝ) * _
    linarith only [ht,hs,hh,stage_large h n]
  rw [count_eq hm,sub_le_iff_le_add] at ht
  exact_mod_cast ht

theorem pointwise :
    ∃ k, ∀ r ≥ k, ∃ G, (∀ d ∈ band G r,
      d ⊆ primes (lowerEnd r) ∧ r^206 < modulus d ∧ modulus d ≤ (r^209)^2) ∧
      ∀ n, base r ≤ n → n < base (r+1) → ¬GoalAt n →
        Low G r n ∨ (0.01*↑(r^209:ℕ)*volume n (lowerEnd r) ≤ (stage r n).card ∧
          (Narrow r n ∨ Sparse n r)) := by
  obtain ⟨Y,a,hY⟩ := setup_exists
  obtain ⟨Z,b,hZ⟩ := Linear.eventual
  refine ⟨a+b+2^843,fun r hr => ?_⟩
  have h := hY.mono (show a ≤ r by omega)
  obtain ⟨G,hg⟩ := lower_exists h.pos h.large h.le
  refine ⟨G,fun _ => band_range h hg,fun n hl hu hf => ?_⟩
  have hm : Located Z r n := ⟨hZ _ ((by omega : b ≤ r).trans
    (Nat.le_self_pow (by decide : 100 ≠ 0) r)),by omega,hl,hu⟩
  exact or_iff_not_imp_left.mpr fun h₁ => ⟨stage_size h hg hl h₁,
    or_iff_not_imp_left.mpr (final_part h hg hm hf h₁)⟩

end
end LastPair


end A262954
