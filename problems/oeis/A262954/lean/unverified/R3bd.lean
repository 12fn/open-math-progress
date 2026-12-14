import R3bc
open OMA.S_oeis_a262954
namespace A262954

namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

open DivSum
variable {X K i b : ℕ}
open scoped Classical

variable {D R k l a : ℕ}
open Straight (near)

def window (n Z X Y i : ℕ) : ℚ :=
  ∑ m ∈ rdiv Z (Sift.residual n i) with X < m ∧ m ≤ Y, (chi 1 m:ℚ)

theorem window_le (hz : 1 < Z) (hk : 8*n+1 ≤ Z^K) (X Y i : ℕ) :
    |window n Z X Y i| ≤ 2^K := by
  have hd := rdiv_card hz (SplitSieve.res_pos n i)
    (show Sift.residual n i ≤ Z^K by unfold Sift.residual; omega)
  apply le_trans (abs_sum_le_sum_abs ..)
  have he (m : ℕ) : |(chi 1 m:ℚ)| = 1 := by unfold chi; split <;> norm_num
  simp only [he,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_filter_le _ _).trans hd

theorem pool_div (hn : (2*H)^4 ≤ n) (hi : i ∈ Straight.pool n H Z) :
    rdiv Z (Sift.residual n i) = (Sift.residual n i).divisors :=
  filter_true_of_mem (fun _ hm => rough_of_dvd (Straight.pool_rough hn hi)
    (Nat.mem_divisors.mp hm).1)

theorem window_near (hn : (2*H)^4 ≤ n) (hi : i ∈ Straight.pool n H Z) (h : X ≤ Y) :
    (window n Z X Y i:ℝ) = near Y (Sift.residual n i) - near X (Sift.residual n i) := by
  rw [window,pool_div hn hi,Rat.cast_sum,Straight.near,Straight.near,
    sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  by_cases ht : m ≤ X
  · simp [ht,ht.trans h,not_lt.mpr ht]
  simp [ht,lt_of_not_ge ht,apply_ite (Rat.cast : ℚ → ℝ)]

def prefixTotal (n H Z X : ℕ) := ∑ i ∈ Straight.pool n H Z, near X (Sift.residual n i)

theorem window_flat (hn : (2*H)^4 ≤ n) (hk : 8*n+1 ≤ (cutoff j)^K)
    (hs : 120*2^257+124 ≤ s) (hh : (cutoff j)^(4*s+498) ≤ H)
    (hl : K+124 ≤ 256*s) (h : X ≤ Y)
    (hg : flat H (cutoff j) (4*s) (window n (cutoff j) X Y) (small j)) :
    |prefixTotal n H (cutoff j) Y - prefixTotal n H (cutoff j) X| ≤
      Straight.scale n H (cutoff j) * (1/2^123) := by
  have ha : 0 ≤ small j := by unfold small; positivity
  have he := multi_flat ha (by positivity : (0:ℚ) ≤ 2^K)
    (fun i _ => window_le (cutoff_le j) hk X Y i) hg hh hs n
  have hv := he.trans (mul_le_mul_of_nonneg_left (amount_flat n hl) (by positivity))
  have hu := (Rat.cast_le (K:=ℝ)).mpr hv
  rw [Rat.cast_abs,Rat.cast_sum] at hu
  change |∑ i ∈ Straight.pool n H (cutoff j), (window n (cutoff j) X Y i:ℝ)| ≤ _ at hu
  rw [sum_congr rfl (fun i hi => window_near hn hi h),sum_sub_distrib] at hu
  push_cast at hu
  unfold Straight.scale Straight.delta prefixTotal Straight.pool
  rw [mul_assoc]
  exact hu

end
end Bands

end A262954
