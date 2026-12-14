import R5bl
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

def toll := bands.card * (64*coef 1)

theorem toll_nn : 0 ≤ toll :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (coef_pos _).le)

def failed (r : ℕ) := bands.biUnion fun j => (grid r).biUnion (screen r j)

theorem part_bound (hr : 0 < r) (hj : j ∈ bands) :
    (((grid r).biUnion (screen r j)).card:ℝ) ≤ 64*coef 1*r^10834 := by
  have he : (((grid r).biUnion (screen r j)).card:ℝ) ≤ ∑ k ∈ grid r,
      ((screen r j k).card:ℝ) := by exact_mod_cast card_biUnion_le
  apply he.trans
  apply (sum_le_sum fun k hk => narrow hr hj hk).trans
  rw [sum_const,nsmul_eq_mul,grid,Nat.card_Ico]
  have ht : ((r^4-r^3:ℕ):ℝ) ≤ (r:ℝ)^4 := by exact_mod_cast Nat.sub_le (r^4) (r^3)
  have hp := coef_pos 1
  apply (mul_le_mul_of_nonneg_right ht (by positivity :
    (0:ℝ) ≤ 64*coef 1*r^10830)).trans
  rw [mul_left_comm,← pow_add]

theorem failed_bound (hr : 0 < r) :
    ((failed r).card:ℝ) ≤ toll*r^10834 := by
  have he : ((failed r).card:ℝ) ≤ ∑ j ∈ bands,
      (((grid r).biUnion (screen r j)).card:ℝ) := by unfold failed; exact_mod_cast card_biUnion_le
  apply he.trans
  apply (sum_le_sum fun j hj => part_bound hr hj).trans
  rw [sum_const,nsmul_eq_mul,toll,← mul_assoc (bands.card:ℝ)]

theorem steady_out (hn : n < r^14441) (hh : n ∉ failed r) : Steady n r := by
  intro j hj k hk
  exact le_of_not_gt fun ht => hh (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨k,hk,
    mem_filter.mpr ⟨mem_range.mpr hn,ht⟩⟩⟩)

theorem grid_locate (hr : 0 < r) (hj : j ∈ bands) (hl : r^j ≤ L) (hu : L < r^(j+1)) :
    ∃ k ∈ grid r, pointAt r j k ≤ L ∧ L < pointAt r j (k+1) := by
  have hp := pow_pos hr (j-3)
  rw [← grid_start hj] at hl
  rw [← grid_end hj] at hu
  exact ⟨L/r^(j-3),mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr hl,
    (Nat.div_lt_iff_lt_mul hp).mpr hu⟩,Nat.div_mul_le_self _ _,by
      rw [pointAt,mul_comm]
      exact Nat.lt_mul_div_succ _ hp⟩

theorem drift_add (ha : a ≤ b) (hb : b ≤ k) (n : ℕ) :
    drift (pool a k) n = drift (pool a b) n + drift (pool b k) n := by
  simp only [drift,Uniform.pool_sdiff,sum_sdiff_eq_sub (primes_mono ha),
    sum_sdiff_eq_sub (primes_mono hb),sum_sdiff_eq_sub (primes_mono (ha.trans hb))]
  ring

theorem narrow_drift (hr : 0 < r) (hj : j ∈ bands) (hk : k ∈ grid r)
    (_hl : pointAt r j k ≤ L) (hu : L < pointAt r j (k+1)) (n : ℕ) :
    |drift (pool (pointAt r j k) L) n| * (r:ℝ)^2 ≤ 1 := by
  let S := pool (pointAt r j k) L
  have ht : S ⊆ Ioc (pointAt r j k) L := fun _ h =>
    mem_Ioc.mpr ⟨(mem_pool.mp h).2.2.2,(mem_pool.mp h).2.2.1⟩
  have hc := card_le_card ht
  rw [Nat.card_Ioc] at hc
  rw [pointAt,add_mul,one_mul] at hu
  have hv : (S.card:ℝ) ≤ (r:ℝ)^(j-3) := by
    exact_mod_cast (show S.card ≤ r^(j-3) by rw [pointAt] at hc; omega)
  have he (p : ℕ) (hp : p ∈ S) : |bias p n| ≤ 1/((r:ℝ)^j) := by
    obtain ⟨ha,hb,hc,hd⟩ := mem_pool.mp hp
    apply (bias_bound (mem_primes.mpr ⟨ha,hb,hc⟩) n).trans
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (grid_lo hj hk).trans hd.le
  apply (mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs ..).trans (sum_le_sum he))
    (sq_nonneg (r:ℝ))).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity))
    (sq_nonneg (r:ℝ))).trans
  rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by exact_mod_cast hr : (1:ℝ) ≤ r)
    (by have := mem_Ico.mp hj; omega)

end
end Rows5


end A262954
