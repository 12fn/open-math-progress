import R4be
open OMA.S_oeis_a262954
namespace A262954
namespace Moments
open Finset Sift
open SplitSieve hiding scale
open Straight hiding pool scale
open RedLog (pool mem_pool pool_sub scale factors rate negRate mu)
open A262954.Uniform (roots roots_ok)
open scoped Classical
noncomputable section
variable {n i p q j k K J r H M X Y b W N : ℕ} {S T d e : Finset ℕ} {t u : ℝ}

theorem vol_four (n : ℕ) : volume n (4*(8*n+1)) ≤ 7*(bits n:ℝ) := by
  rw [show 4*(8*n+1) = 2*(2*(8*n+1)) by ring]
  have hh : (1:ℝ) ≤ bits n := by exact_mod_cast bits_pos n
  linarith only [hh,vol_small n,vol_step n (8*n+1),vol_step n (2*(8*n+1))]

theorem fee_volume (n J : ℕ) : volume n (4*(8*n+1))*fee n J ≤ 1/24 := by
  apply le_trans (mul_le_mul_of_nonneg_right (vol_four n) (fee_nn n J))
  linarith only [fee_small n J]

theorem rounded_error (n J : ℕ) :
    |rounded n J (rate n) - test n J (rate n)| ≤ 1/24 := by
  let S := first (ground n) J
  let T := level n (4*(8*n+1))
  have he : S ∩ T ⊆ S := inter_subset_left
  rw [rounded,test,← sum_sub_distrib,← sum_subset he]
  · apply le_trans (abs_sum_le_sum_abs ..)
    apply le_trans _ (fee_volume n J)
    rw [volume,sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (inter_subset_right : S ∩ T ⊆ T)
      (fun _ _ _ => mul_nonneg (rate_nn ..) (fee_nn ..)))
    refine sum_le_sum fun d hd => ?_
    rw [← mul_sub,abs_mul,abs_signed]
    exact mul_le_mul_of_nonneg_left (price_error (mem_inter.mp hd).1) (rate_nn ..)
  intro d hd hu
  have ht : 4*(8*n+1) < modulus d := lt_of_not_ge fun h =>
    hu (mem_inter.mpr ⟨hd,level_mem.mpr ⟨(first_mem.mp hd).1,h⟩⟩)
  obtain ⟨h₁,h₂⟩ := far_zero hd ht
  rw [h₁,h₂,sub_self]

theorem rounded_floor (hn : 0 < n) (hj : 216*bits n^3 ≤ 2^J) :
    1/8 ≤ rounded n J (rate n) := by
  linarith only [test_floor hn hj,(abs_le.mp (rounded_error n J)).1]

def sample (n r i : ℕ) := seen n (r+3*i)

theorem missed (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hs : Explicit.safe n r)
    (hc : Explicit.clear n H r) (hi : i < H) (hj : Odd J) :
    rounded n J (sample n r i) ≤ 0 :=
  rounded_miss (Explicit.fits hn)
    (Explicit.safe_live (Explicit.safe_add hs i) (by omega : r+3*i < 6*H)) (hc i hi) hj


def period (n J : ℕ) := J*(mesh n J*bits n + 1)+1

theorem period_pos (n J : ℕ) : 0 < period n J := Nat.succ_pos _

theorem log_ground (hp : p ∈ ground n) : Real.log p ≤ bits n := by
  obtain ⟨ha,_,hb,_⟩ := mem_pool.mp hp
  exact (Real.log_le_log (by exact_mod_cast ha.pos) (by exact_mod_cast hb :
    (p:ℝ) ≤ ↑(8*n+1:ℕ))).trans (scale_bits n)

theorem slot_le (hp : p ∈ ground n) (J k : ℕ) :
    slot n J k p ≤ mesh n J * bits n + 1 := by
  have he := mul_le_mul_of_nonneg_left (log_ground hp) (Nat.cast_nonneg (α:=ℝ) (mesh n J))
  have h := slot_range hp J k
  dsimp only at h
  have hu : (slot n J k p:ℝ) ≤ (mesh n J:ℝ)*bits n+1 := by
    split at h <;> linarith only [he,h.2]
  exact_mod_cast hu

theorem bin_lt (hd : d ∈ first (ground n) J) (k : ℕ) :
    bin n J k d < period n J := by
  obtain ⟨hs,hc⟩ := first_mem.mp hd
  apply Nat.lt_succ_of_le
  apply le_trans (sum_le_sum fun p hp => slot_le (hs hp) J k)
  simpa using Nat.mul_le_mul_right (mesh n J * bits n + 1) hc

theorem cap_bounds (n J b : ℕ) : 0 ≤ cap n J b ∧ cap n J b ≤ bits n :=
  ⟨le_max_right ..,max_le ((sub_le_self _ (by positivity)).trans (scale_bits n))
    (Nat.cast_nonneg _)⟩

def cell (n J k b : ℕ) :=
  ((ground n).powerset.filter fun d => d.card = k).filter fun d => bin n J k d = b

def term (n J k b : ℕ) (a : ℕ → ℝ) := ∑ d ∈ cell n J k b, w a d

def weight (n J k b : ℕ) := (-1:ℝ)^k * cap n J b

theorem decompose (n J : ℕ) (a : ℕ → ℝ) :
    rounded n J a = ∑ k ∈ range (J+1), ∑ b ∈ range (period n J),
      weight n J k b * term n J k b a := by
  have hk (d : Finset ℕ) (hd : d ∈ first (ground n) J) :
      d.card ∈ range (J+1) := mem_range.mpr (Nat.lt_succ_of_le (first_mem.mp hd).2)
  rw [rounded,← sum_fiberwise_of_maps_to hk]
  refine sum_congr rfl fun k hk => ?_
  have hu : (first (ground n) J).filter (fun d => d.card = k) =
      (ground n).powerset.filter (fun d => d.card = k) := by
    have := mem_range.mp hk
    ext d
    simp only [mem_filter,first]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  have hb (d : Finset ℕ) (hd : d ∈ (first (ground n) J).filter (fun d => d.card = k)) :
      bin n J k d ∈ range (period n J) := mem_range.mpr (bin_lt (mem_filter.mp hd).1 k)
  rw [← sum_fiberwise_of_maps_to hb,hu]
  refine sum_congr rfl fun b _ => ?_
  rw [term,cell,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd,hv⟩ := mem_filter.mp hd
  rw [signed,price,(mem_filter.mp hd).2,hv,weight,mul_right_comm]
 
end
end Moments


end A262954
