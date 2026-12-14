import R5bo
open OMA.S_oeis_a262954
namespace A262954
namespace Rows5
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
open Formula (OK Chosen poly)
variable {J : ℕ}

open Calibrated (Strong SetUp span middle top bottom last W₀ Quiet)
open Progressions (reach)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000
variable {R : ℕ}

open Covariance (Family Design Excess)
open RootMoment (drift Grid coef coef_pos major var_max bias_bound)
variable {L Q : ℕ}

open Covariance (far pairs aggregate join sign join_inj dev_eq pairs_sub larger insert_prod)

def tol (r : ℕ) := (span r:ℝ) * (0.0001/B (last r)^2)

theorem tol_nn (r : ℕ) : 0 ≤ tol r := by unfold tol; positivity

theorem tol_bound (hg : Strong Y r) (n : ℕ) :
    2*tol r*B (last r) < 0.0003*(span r:ℝ)*volume n (last r) := by
  have hp := B_pos (last r)
  have hr : 0 < (span r:ℝ) := by exact_mod_cast pow_pos hg.toSetUp.pos _
  apply lt_of_mul_lt_mul_right _ hp.le
  have hh := mul_le_mul_of_nonneg_left (volume_lower n (last r)) hr.le
  have he : 2*tol r*B (last r)*B (last r) = 0.0002*(span r:ℝ) := by
    rw [tol]
    field_simp
    ring
  linarith only [hh,he,hr]

def reasonable (n r L U : ℕ) (A : ℝ) :=
  Fair (span r) (last r) (fun i => uses n i (pool L U))
    ((span r:ℝ)*harmonic (pool L U)) (tol r) A

theorem amount_bound (hg : Strong Y r) (hw : bottom r ≤ n) (hs : Steady n r)
    (hd : d ⊆ primes (last r)) (ha : (modulus d:ℝ) ≤ A)
    (hl : r^3615 ≤ L) (hu : U ∈ ({middle r,top r} : Finset ℕ))
    (he : reasonable n r L U A) :
    |amount (pool L U) n (span r) d| ≤ 2*tol r*w (rate n) d := by
  have ht := Formula.fair_bound hw he hd ha
  have hp := B_pos (last r)
  have hc := (hs.replace_small hg hl hu).trans (div_le_div_of_nonneg_left
    (by norm_num) (pow_pos hp 2) hg.toSetUp.B_square)
  have hv : 0 ≤ w (rate n) d := prod_nonneg fun _ _ => rate_pos .. 
  have hb := mul_le_mul_of_nonneg_left hc (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (span r)) hv)
  rw [← abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (span r)) hv),← abs_mul,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (span r)) hv)] at hb
  unfold Formula.residue at ht
  simp only [mul_comm (uses n _ _) (w _ d)] at ht
  unfold amount tol at *
  rw [abs_le] at ht hb ⊢
  constructor <;> linarith only [ht,hb]

theorem small_far (hg : Strong Y r) (hc : Family Y r C) (hw : bottom r ≤ n)
    (hs : Steady n r) (hu : U ∈ ({middle r,top r} : Finset ℕ))
    (he : ∀ L ≥ r^3615, reasonable n r L U (reach Y (W₀ r))) :
    aggregate (far C r U) sign (span r) n < 0.0003*(span r:ℝ)*volume n (last r) := by
  apply lt_of_le_of_lt _ (tol_bound hg n)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Formula.mass_le hc.sizes n)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (tol_nn r)))
  rw [aggregate,far_sum hg hc,Formula.mass,mul_sum]
  apply sum_le_sum
  intro d hd
  obtain ⟨ht,ha⟩ := hc.sizes d hd
  have hl := low_bound hg.toSetUp.pos (mod_pos ht)
    (show modulus d ≤ r^3605 by exact_mod_cast ha.trans hg.reach_bound)
  have hv : last r ≤ low r (modulus d) :=
    (Nat.pow_le_pow_right hg.toSetUp.pos (by decide : 1000 ≤ 3615)).trans hl
  rw [far_term ht hv hw]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact amount_bound hg hw hs ht ha hl hu (he _ hl)

end
end Rows5


end A262954
