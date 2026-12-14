import R5bh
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

def spikes (C : Finset (Finset ℕ)) (r U : ℕ) :=
  {n ∈ range (r^14441) | (r:ℝ)^3608 ≤ aggregate (near C r U) sign (span r) n}

theorem spikes_bound (hg : Strong Y r) (hc : Family Y r C)
    (hu : last r ≤ U) (ht : U ≤ top r) :
    ((spikes C r U).card:ℝ) ≤ 128*(r:ℝ)^10837 := by
  have hr : 0 < r := hg.toSetUp.pos
  have hl : spikes C r U ⊆ range (r^14441) := filter_subset ..
  have he := (near_box hg hc hu ht).sparse (pow_pos hr _) (fun d _ => sign_le d) hl
    (by positivity : 0 ≤ (r:ℝ)^3608) (fun _ h => (mem_filter.mp h).2)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((r:ℝ)^3608)^2)
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (B_top hg) (mul_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 128) (Nat.cast_nonneg (r^14441))) (Nat.cast_nonneg (span r)))).trans
  rw [span,Nat.cast_pow,Nat.cast_pow,← pow_mul,mul_assoc (128:ℝ),← pow_add,
    mul_assoc,← pow_add,mul_assoc,← pow_add]

theorem short_cost (hg : Strong Y r) (n : ℕ) :
    (r:ℝ)^3608 ≤ 0.001*(span r:ℝ)*volume n (last r) := by
  have hr : 0 < r := hg.toSetUp.pos
  have hn : B (last r) ≤ r := (le_self_pow₀ (B_ge _) (by decide : 2 ≠ 0)).trans hg.toSetUp.B_square
  have hl := (volume_lower n (last r)).trans
    (mul_le_mul_of_nonneg_left hn (volume_pos ..).le)
  have hk : (1000:ℝ) ≤ r := by exact_mod_cast hg.kilo
  have ht : 1 ≤ 0.001*(r:ℝ) := by linarith only [hk]
  have hu := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le ht hl)
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) r) 3608)
  rw [span,Nat.cast_pow,pow_succ (r:ℝ) 3609,pow_succ (r:ℝ) 3608]
  linarith only [hu]

def Excess (C : Finset (Finset ℕ)) (n r : ℕ) :=
  ∃ U ∈ ({middle r,top r} : Finset ℕ),
    0.0003*(span r:ℝ)*volume n (last r) ≤ aggregate (far C r U) sign (span r) n

theorem use_gap (hg : Strong Y r) (hc : Family Y r C) (hl : bottom r ≤ n)
    (hu : n < bottom (r+1)) (hf : ¬GoalAt n) (hq : Quiet n r)
    (ha : n ∉ spikes C r (middle r)) (hb : n ∉ spikes C r (top r)) : Excess C n r := by
  have ht := hg.test hl hu (hq.mild hg.toSetUp) (hq.small hg.toSetUp)
  have he := Formula.large_gap hc ht hf
  have hm : last r ≤ middle r := Nat.pow_le_pow_right hg.toSetUp.pos (by decide : 1000 ≤ 3630)
  have hn : n ∈ range (r^14441) := mem_range.mpr (by have := hg.upper hu; omega)
  have h₁ := lt_of_not_ge (show ¬(r:ℝ)^3608 ≤
    aggregate (near C r (middle r)) sign (span r) n from fun h => ha (mem_filter.mpr ⟨hn,h⟩))
  have h₂ := lt_of_not_ge (show ¬(r:ℝ)^3608 ≤
    aggregate (near C r (top r)) sign (span r) n from fun h => hb (mem_filter.mpr ⟨hn,h⟩))
  rw [gap_split hg hc hl hm,gap_split hg hc hl (hm.trans ht.order)] at he
  rw [Excess]
  by_contra! hh
  linarith only [he,short_cost hg n,h₁,h₂,hh (middle r) (by simp),hh (top r) (by simp)]

end
end Covariance


end A262954
