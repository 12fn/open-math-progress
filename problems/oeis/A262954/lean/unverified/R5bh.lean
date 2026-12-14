import R5bg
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

def Family (Y r : ℕ) (C : Finset (Finset ℕ)) :=
  Chosen Y (Calibrated.first r) (last r) (W₀ r) C

theorem family_exists (hg : Strong Y r) : ∃ C, Family Y r C :=
  Formula.fromPlan (hg.toSetUp.plan true)

def near (C : Finset (Finset ℕ)) (r U : ℕ) :=
  {d ∈ pairs C (last r) U | modulus d ≤ r^7220}

def far (C : Finset (Finset ℕ)) (r U : ℕ) :=
  {d ∈ pairs C (last r) U | r^7220 < modulus d}

theorem gap_split (hg : Strong Y r) (hc : Family Y r C)
    (hw : bottom r ≤ n) (hu : last r ≤ U) :
    Formula.gap C n (span r) (last r) U =
      aggregate (near C r U) sign (span r) n + aggregate (far C r U) sign (span r) n := by
  rw [gap_eq hc.sizes hw hu,aggregate,aggregate,aggregate,near,far]
  simpa only [not_le] using
    (sum_filter_add_sum_filter_not (pairs C (last r) U) (fun d => modulus d ≤ r^7220)
      (fun d => sign d * dev (span r) d n)).symm

theorem near_box (hg : Strong Y r) (hc : Family Y r C)
    (hu : last r ≤ U) (ht : U ≤ top r) : Box (top r) (r^14441) (near C r U) := by
  refine ⟨fun _ hd => (pairs_sub hc.sizes hu (mem_filter.mp hd).1).trans (primes_mono ht),?_⟩
  intro d hd
  have hl := (mem_filter.mp hd).2
  apply le_trans (Nat.mul_le_mul (le_trans (by decide : 8 ≤ 1000) hg.kilo)
    (Nat.pow_le_pow_left hl 2))
  rw [← pow_mul,← pow_succ']
 
theorem far_size (hg : Strong Y r) (hc : Family Y r C)
    (ht : U ≤ top r) (hd : d ∈ far C r U) : r^7220 < modulus d ∧ modulus d ≤ r^14416 := by
  obtain ⟨hd,hl⟩ := mem_filter.mp hd
  refine ⟨hl,?_⟩
  obtain ⟨e,he,p,hp,rfl⟩ := pairs_spec.mp hd
  have he' : modulus e ≤ r^3605 := by exact_mod_cast (hc.sizes e he).2.trans hg.reach_bound
  rw [modal (larger (hc.sizes _ he).1 hp)]
  apply (Nat.mul_le_mul ((mem_pool.mp hp).2.2.1.trans ht) he').trans
  rw [top,← pow_add]

theorem B_top (hg : Strong Y r) : B (top r)^2 ≤ (r:ℝ)^2 := by
  have h := hg.toSetUp
  have ht : last r ≤ top r := Nat.pow_le_pow_right h.pos (by decide : 1000 ≤ 10811)
  have hn := h.starts.trans h.ends
  have hl : 0 < last r := h.base.trans_le hn
  have he := (Real.log_le_log (by exact_mod_cast hl : (0:ℝ) < last r)
    (by exact_mod_cast Nat.le_succ (last r) : (last r:ℝ) ≤ ↑(last r + 1:ℕ))).trans
    (scale_lo h.base h.large hn)
  have hv := scale_hi h.base h.large (hn.trans ht)
  rw [last,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
  rw [top,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hv
  have hx : B (top r) ≤ 12*B (last r) := by
    apply le_of_mul_le_mul_left _ h.cpos
    rw [top,last]
    linarith only [hv,he,h.lpos]
  apply (pow_le_pow_left₀ (B_pos _).le hx 2).trans
  rw [mul_pow,sq (r:ℝ)]
  exact mul_le_mul (by exact_mod_cast (show 12^2 ≤ r by have := hg.kilo; omega))
    h.B_square (sq_nonneg _) (Nat.cast_nonneg _)

end
end Covariance


end A262954
