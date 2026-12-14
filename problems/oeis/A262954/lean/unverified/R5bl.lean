import R5bk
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

def bands := Ico 3615 10811

def grid (r : ℕ) := Ico (r^3) (r^4)

def pointAt (r j k : ℕ) := k*r^(j-3)

def width (j : ℕ) := max 14441 ((j+1)*2)

def screen (r j k : ℕ) :=
  {n ∈ range (r^14441) |
    1 < |drift (pool (pointAt r j k) (r^(j+1))) n| * (r:ℝ)^2}

def Steady (n r : ℕ) := ∀ j ∈ bands, ∀ k ∈ grid r,
  |drift (pool (pointAt r j k) (r^(j+1))) n| * (r:ℝ)^2 ≤ 1

theorem width_le (hj : j ∈ bands) : width j + 4 ≤ 10830+j := by
  have := mem_Ico.mp hj
  unfold width
  omega

theorem grid_start (hj : j ∈ bands) (r : ℕ) : pointAt r j (r^3) = r^j := by
  rw [pointAt,← pow_add,show 3+(j-3)=j by have := mem_Ico.mp hj; omega]

theorem grid_end (hj : j ∈ bands) (r : ℕ) : pointAt r j (r^4) = r^(j+1) := by
  rw [pointAt,← pow_add,show 4+(j-3)=j+1 by have := mem_Ico.mp hj; omega]

theorem grid_lo (hj : j ∈ bands) (hk : k ∈ grid r) : r^j ≤ pointAt r j k := by
  rw [← grid_start hj]
  exact Nat.mul_le_mul_right _ (mem_Ico.mp hk).1

theorem narrow (hr : 0 < r) (hj : j ∈ bands) (hk : k ∈ grid r) :
    ((screen r j k).card:ℝ) ≤ 64*coef 1*(r:ℝ)^10830 := by
  let S := pool (pointAt r j k) (r^(j+1))
  have hs : S ⊆ primes (r^(j+1)) := by unfold S; rw [Uniform.pool_sdiff]; exact sdiff_subset
  have hs' : S ⊆ Ioc (r^j) (r^(j+1)) := by
    intro p hp
    obtain ⟨_,_,ha,hb⟩ := mem_pool.mp hp
    exact mem_Ioc.mpr ⟨(grid_lo hj hk).trans_lt hb,ha⟩
  have ht : Grid (r^(j+1)) (r^width j) (2*1) := by
    refine ⟨pow_pos hr _,?_⟩
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hr (le_max_right ..)
  have hu : screen r j k ⊆ range (r^width j) :=
    (filter_subset ..).trans (range_mono (Nat.pow_le_pow_right hr (le_max_left ..)))
  have he := major ht hs
  rw [pow_one] at he
  have hp := coef_pos 1
  have hv := he.trans (mul_le_mul_of_nonneg_left (var_max (pow_pos hr j) hs') (by positivity))
  have hl : ((screen r j k).card:ℝ) ≤
      (∑ n ∈ range (r^width j), drift S n ^ 2)*(r:ℝ)^4 := by
    rw [sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity))
    have hh (n : ℕ) (hn : n ∈ screen r j k) : (1:ℝ) ≤ drift S n ^ 2 * (r:ℝ)^4 := by
      have h₁ : 1 < |drift S n| * (r:ℝ)^2 := (mem_filter.mp hn).2
      have h₂ := one_le_pow₀ h₁.le (n:=2)
      rw [mul_pow,sq_abs,← pow_mul] at h₂
      exact h₂
    simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum hh
  apply hl.trans
  apply (mul_le_mul_of_nonneg_right hv (by positivity : (0:ℝ) ≤ (r:ℝ)^4)).trans
  push_cast
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    mul_right_comm (64:ℝ),mul_assoc,← pow_add,mul_assoc (64*coef 1) _ ((r:ℝ)^j),← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hr :
    (1:ℝ) ≤ r) (width_le hj)) (by positivity)

end
end Rows5


end A262954
