import R5bi
open OMA.S_oeis_a262954
namespace A262954
namespace Covariance
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s P₀ : ℕ} {S T d e : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
open Moments (seen signed rate_pos)
open Straight (w)
variable {C E : Finset (Finset ℕ)} {wt : Finset ℕ → ℝ}
open Progressions (select Fair unit_fair)
open RootMoment (points points_pos bias bias_eq zero_prog count_root)
open Shield (weight weight_nonneg weight_total weight_zero weighted_major)
variable {F : ℕ → ℕ → ℝ}
open Formula (OK Chosen gap poly)
variable {J : ℕ}

open Calibrated (Strong SetUp span middle top bottom last W₀ Quiet)
open Progressions (reach)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000
variable {R : ℕ}

variable {G : ℕ → Finset (Finset ℕ)}
open Calibrated (bottom_mono bottom_ge bottom_low)

structure Design (Y k : ℕ) (G : ℕ → Finset (Finset ℕ)) : Prop where
  ready : Strong Y k
  good : ∀ r ≥ k, Family Y r (G r)

theorem has_design : ∃ Y k G, Design Y k G := by
  obtain ⟨Y,k,hg⟩ := Calibrated.strong_start
  have he (r : ℕ) : ∃ C, k ≤ r → Family Y r C := by
    by_cases hr : k ≤ r
    · obtain ⟨C,hc⟩ := family_exists (hg.mono hr)
      exact ⟨C,fun _ => hc⟩
    exact ⟨∅,fun h => False.elim (hr h)⟩
  choose G hG using he
  exact ⟨Y,k,G,hg,hG⟩

def miss (G : ℕ → Finset (Finset ℕ)) (n r : ℕ) :=
  ¬GoalAt n ∧ ¬(Quiet n r ∧ Excess (G r) n r)

def shell (G : ℕ → Finset (Finset ℕ)) (r : ℕ) :=
  {n ∈ Ico (bottom r) (bottom (r+1)) | miss G n r}

def cost := Calibrated.cost + 256

theorem cost_nn : 0 ≤ cost := add_nonneg Calibrated.cost_nn (by norm_num)

theorem shell_sub (hg : Strong Y r) (hc : Family Y r (G r)) :
    shell G r ⊆ Calibrated.shell r ∪ spikes (G r) r (middle r) ∪ spikes (G r) r (top r) := by
  intro n hn
  obtain ⟨h,hf,hn⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp h
  rw [mem_union,mem_union]
  by_contra! hh
  have hq : Quiet n r := by
    by_contra ht
    exact hh.1.1 (mem_filter.mpr ⟨mem_range.mpr hu,ht⟩)
  exact hn ⟨hq,use_gap hg hc hl hu hf hq hh.1.2 hh.2⟩

theorem shell_bound (hg : Strong Y r) (hc : Family Y r (G r)) :
    ((shell G r).card:ℝ) ≤ cost*r^10837 := by
  have he := (card_le_card (shell_sub hg hc)).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have ht : ((shell G r).card:ℝ) ≤ (Calibrated.shell r).card +
      ((spikes (G r) r (middle r)).card:ℝ) + (spikes (G r) r (top r)).card := by exact_mod_cast he
  have h₁ : last r ≤ middle r := Nat.pow_le_pow_right hg.toSetUp.pos (by decide : 1000 ≤ 3630)
  have h₂ : middle r ≤ top r := Nat.pow_le_pow_right hg.toSetUp.pos (by decide : 3630 ≤ 10811)
  have hh := (Calibrated.shell_bound hg).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hg.toSetUp.pos : (1:ℝ) ≤ r) (by decide : 10812 ≤ 10837))
    Calibrated.cost_nn)
  apply ht.trans
  rw [cost]
  linarith only [hh,spikes_bound hg hc h₁ h₂,spikes_bound hg hc (h₁.trans h₂) le_rfl]

end
end Covariance


end A262954
