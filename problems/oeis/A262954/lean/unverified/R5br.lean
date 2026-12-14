import R5bq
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

def Spike (n r : ℕ) :=
  ∃ d ⊆ primes (last r), modulus d ≤ r^3605 ∧ ∃ a < modulus d,
  ∃ U ∈ ({middle r,top r} : Finset ℕ), ∃ L ≥ r^3615, L < U ∧
    tol r / (modulus d:ℝ) <
      |(omegaAt n (span r) (modulus d) a L U:ℝ) -
       (span r:ℝ)*harmonic (pool L U)/modulus d|

theorem long_primes (hg : Strong Y r) (hl : r^3615 ≤ L) : 4*span r ≤ L := by
  have ha : 4 ≤ r := (by decide : 4 ≤ 1000).trans hg.kilo
  apply le_trans (Nat.mul_le_mul_right _ ha)
  rw [span,← pow_succ']
  exact (Nat.pow_le_pow_right hg.toSetUp.pos (by decide : 3611 ≤ 3615)).trans hl

theorem to_spike (hg : Strong Y r) (hw : bottom r ≤ n) (hl : r^3615 ≤ L)
    (hu : U ∈ ({middle r,top r} : Finset ℕ))
    (he : ¬reasonable n r L U (reach Y (W₀ r))) : Spike n r := by
  by_contra hn
  apply he
  refine ⟨fun _ => uses_nn ..,mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => by positivity),tol_nn _,?_⟩
  intro d hd ha a hb
  rw [row_eq hw (long_primes hg hl)]
  by_cases ht : L < U
  · exact le_of_not_gt fun h => hn ⟨d,hd,by exact_mod_cast ha.trans hg.reach_bound,
      a,hb,U,hu,L,hl,ht,h⟩
  simp only [omegaAt,harmonic,no_pool (le_of_not_gt ht),filter_empty,card_empty,Nat.cast_zero,
    sum_empty,mul_zero,zero_div,sub_zero,abs_zero]
  exact div_nonneg (tol_nn _) (Nat.cast_nonneg _)

theorem of_excess (hg : Strong Y r) (hc : Family Y r C) (hw : bottom r ≤ n)
    (hs : Steady n r) (he : Excess C n r) : Spike n r := by
  obtain ⟨U,hu,he⟩ := he
  by_contra hh
  exact he.not_gt (small_far hg hc hw hs hu (fun L hl => by
    by_contra ht; exact hh (to_spike hg hw hl hu ht)))

theorem tol_low (hg : Strong Y r) (hm : 0 < m) (ha : m ≤ r^3605) :
    (r:ℝ)^3 ≤ tol r / (m:ℝ) := by
  have hr : (0:ℝ) < r := by exact_mod_cast hg.toSetUp.pos
  have hr' : (10000:ℝ) ≤ r := by
    exact_mod_cast (show 10000 ≤ r by have := big hg; omega)
  have hl : 1 ≤ (r:ℝ)*0.0001 := by linarith
  have hp := B_pos (last r)
  rw [le_div_iff₀ (by exact_mod_cast hm : (0:ℝ) < m),tol,span,Nat.cast_pow,
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left
    (by exact_mod_cast ha : (m:ℝ) ≤ (r:ℝ)^3605) (by positivity))
    hg.toSetUp.B_square (sq_nonneg _) (by positivity)).trans
  rw [← pow_add,← pow_succ,show 3610 = (3+3605+1)+1 from rfl,pow_succ _ (3+3605+1),mul_assoc]
  exact le_mul_of_one_le_right (by positivity) hl

end
end Rows5


end A262954
