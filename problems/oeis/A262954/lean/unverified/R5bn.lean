import R5bm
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

theorem no_pool (he : b ≤ a) : pool a b = ∅ := by
  rw [Uniform.pool_sdiff]
  exact sdiff_eq_empty_iff_subset.mpr (primes_mono he)

theorem Steady.local_bound (h : Steady n r) (hr : 0 < r) (hj : j ∈ bands)
    (hl : r^j ≤ L) :
    |drift (pool L (r^(j+1))) n| * (r:ℝ)^2 ≤ 2 := by
  by_cases hu : r^(j+1) ≤ L
  · simp only [no_pool hu,drift,sum_empty,abs_zero,zero_mul]; norm_num
  obtain ⟨k,hk,ha,hb⟩ := grid_locate hr hj hl (lt_of_not_ge hu)
  have he := h j hj k hk
  have ht := narrow_drift hr hj hk ha hb n
  rw [drift_add ha (lt_of_not_ge hu).le] at he
  have hm (x y : ℝ) : |y| ≤ |x+y| + |x| := by
    simpa using abs_sub (x+y) x
  apply (mul_le_mul_of_nonneg_right (hm (drift (pool (pointAt r j k) L) n) _)
    (sq_nonneg _)).trans
  rw [add_mul]
  exact (add_le_add he ht).trans (by norm_num)

theorem Steady.global_bound (h : Steady n r) (hr : 0 < r)
    (hl : r^3615 ≤ L) (ha : 3615 ≤ b) (hb : b ≤ 10811) :
    |drift (pool L (r^b)) n| * (r:ℝ)^2 ≤ 2*(b:ℝ) := by
  induction b, ha using Nat.le_induction with
  | base => simp only [no_pool hl,drift,sum_empty,abs_zero,zero_mul]; positivity
  | succ j hj ih =>
    have hk : j ∈ bands := mem_Ico.mpr ⟨hj,hb⟩
    rcases le_total L (r^j) with he|he
    · rw [drift_add he (Nat.pow_le_pow_right hr (Nat.le_succ _))]
      apply (mul_le_mul_of_nonneg_right (abs_add_le ..) (sq_nonneg _)).trans
      rw [add_mul,Nat.cast_add,Nat.cast_one]
      linarith only [ih (by omega),h.local_bound hr hk (le_refl (r^j))]
    apply (h.local_bound hr hk he).trans
    push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]

def harmonic (S : Finset ℕ) := ∑ p ∈ S, 1/(p:ℝ)

theorem Steady.replacement (h : Steady n r) (hr : 0 < r)
    (hl : r^3615 ≤ L) (hu : U ∈ ({middle r,top r} : Finset ℕ)) :
    |harmonic (pool L U) - ∑ p ∈ pool L U, rate n p| * (r:ℝ)^2 ≤ 22000 := by
  rw [abs_sub_comm,harmonic,← sum_sub_distrib]
  simp_rw [← bias_eq]
  change |drift (pool L U) n| * _ ≤ _
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl
  · apply (h.global_bound hr hl (b:=3630) (by decide) (by decide)).trans; norm_num
  apply (h.global_bound hr hl (b:=10811) (by decide) (by decide)).trans; norm_num

theorem big (hg : Strong Y r) : 220000000 ≤ r :=
  le_trans (by decide : 220000000 ≤ 2^28)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 28 ≤ 14447)).trans hg.huge)

theorem Steady.replace_small (h : Steady n r) (hg : Strong Y r)
    (hl : r^3615 ≤ L) (hu : U ∈ ({middle r,top r} : Finset ℕ)) :
    |harmonic (pool L U) - ∑ p ∈ pool L U, rate n p| ≤ 0.0001/(r:ℝ) := by
  have hp : (0:ℝ) < r := by exact_mod_cast hg.toSetUp.pos
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,← sq]
  apply (h.replacement hg.toSetUp.pos hl hu).trans
  linarith only [show (220000000:ℝ) ≤ r by exact_mod_cast big hg]

end
end Rows5


end A262954
