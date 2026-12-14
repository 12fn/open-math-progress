import R3w
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

def obs (n N i : ℕ) := hits n (N^33) N i - ∑ p ∈ window N (N^33), (1:ℝ)/p
def totalHits (n N i : ℕ) :=
  ∑ p ∈ primes (N^33), if p ∣ Sift.residual n i then (1:ℝ) else 0

theorem baseline (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    ∑ p ∈ window N (N^33), (1:ℝ)/p ≤ 1.76 := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<33)
    (show (33:ℝ) ≤ 32*(33/32) by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num), show (32:ℝ) = 2^5 by norm_num,
    Real.log_pow,Nat.cast_ofNat] at hl
  have hh : Real.log (33/32) ≤ 0.03125 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<33/32)]
  have ht : 2*(∑ p ∈ window N (N^33), (1:ℝ)/p) = R (N^33) - R N := by
    rw [R,R,← sum_sdiff_eq_sub (primes_mono (Nat.le_self_pow (by decide) N)),mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold g; ring
  have he := R_bound_pow hn hz (k:=33) (by decide)
  rw [Nat.cast_ofNat] at he
  norm_num at hl
  linarith only [hl,hh,ht,he,Real.log_two_lt_d9]

theorem totalHits_lower (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ N^33)
    (hi : i < H) (hf : ¬∃ y, P n (point n i) y) : 2 ≤ totalHits n N i := by
  have hr : 0 < Sift.residual n i := by unfold Sift.residual; omega
  obtain ⟨b,k,_,_,he,hb⟩ := Nat.sq_mul_squarefree_of_pos hr
  have ht := card_pos.mpr (reds_nonempty hn hi he hb hf)
  have ha := reds_even hb (squarefree_residue he).2
  have hv : 2 ≤ (reds b).card := by omega
  have hd : b ∣ Sift.residual n i := by rw [← he]; exact dvd_mul_left ..
  let s := {p ∈ primes (N^33) | p ∣ Sift.residual n i}
  have hs : reds b ⊆ s := by
    intro p hp
    obtain ⟨hp,hm⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
    have h := h₂.trans hd
    have hl := Nat.le_of_dvd hr h
    unfold Sift.residual at hl
    exact mem_filter.mpr ⟨mem_primes.mpr ⟨h₁,hm,by omega⟩,h⟩
  rw [totalHits,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hv.trans (card_le_card hs)


theorem totalHits_upper (hn : (2*H)^4 ≤ n) (hi : i < H) :
    totalHits n N i ≤ hits n (N^33) N i + ∑ p ∈ primes N, I n p (point n i) := by
  rw [totalHits,← sum_sdiff (primes_mono (Nat.le_self_pow (by decide) N))]
  apply add_le_add le_rfl
  refine sum_le_sum fun p hp => ?_
  split
  next h =>
    have hb : point n i % p ∈ blocked n p :=
      (residue_divides (mem_primes.mp hp).1 (phase_spec hn hi).1).mpr h
    rw [I,if_pos ((pad_spec n hp).1 hb)]
  next => exact I_nn ..

theorem Y_abs (n x : ℕ) (hp : p ∈ primes N) : |Y n p x| ≤ 2 := by
  by_cases h : x%p ∈ padded n p
  · rw [one_Y n x h]; norm_num
  · rw [zero_Y n x h,abs_of_pos (odds_pos hp)]
    exact odds_le hp

theorem F_abs (n x N : ℕ) (w : Weight) : |F n (primes N) w x| ≤ cost (primes N) w := by
  apply le_trans (abs_sum_le_sum_abs ..)
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Yd,abs_prod,size,← prod_const]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp =>
    (Y_abs n x (mem_powerset.mp hd hp)).trans (by norm_num))

def wt (n N i : ℕ) := F n (primes N) (W N) (point n i) ^ 2

theorem wt_nn (n N i : ℕ) : 0 ≤ wt n N i := sq_nonneg _

theorem wt_le (n i : ℕ) (hN : 0 < N) : wt n N i ≤ K N := by
  rw [wt,← sq_abs]
  exact le_trans (pow_le_pow_left₀ (abs_nonneg _) (F_abs ..) 2) (W_cost hN)

theorem mass_misses (hN : 0 < N) (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ N^33)
    (hf : ¬GoalAt n) :
    2*(∑ i ∈ range H, wt n N i) ≤
      (∑ i ∈ range H, totalHits n N i * wt n N i) + 2*K N := by
  obtain ⟨t,hs,hc,ht⟩ := misses_subset (range H) hf
  have h₁ : ∑ i ∈ range H \ t, wt n N i ≤ K N := by
    apply le_trans (sum_le_sum fun i _ => wt_le n i hN)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_of_le_one_left (K_nn N)
    rw [card_sdiff_of_subset hs]
    exact_mod_cast (by omega : (range H).card-t.card ≤ 1)
  have h₂ : 2*(∑ i ∈ t, wt n N i) ≤ ∑ i ∈ range H, totalHits n N i * wt n N i := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ =>
      mul_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (wt_nn ..)))
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (totalHits_lower hn hy (mem_range.mp (hs hi)) (ht i hi)) (wt_nn ..)
  rw [← sum_sdiff hs (f:=wt n N)]
  linarith


def weighted (n N H : ℕ) := ∑ i ∈ range H, obs n N i * wt n N i

theorem obs_raw (hN : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ N^33) (hf : ¬GoalAt n) :
    0.24*(∑ i ∈ range H, wt n N i) ≤ weighted n N H +
      (H:ℝ)*B N*(0.501*(Real.log N)^2) + (2+4*((primes N).card:ℝ))*K N := by
  have h (i : ℕ) (hi : i ∈ range H) : totalHits n N i*wt n N i ≤
      obs n N i*wt n N i + 1.76*wt n N i +
      ∑ p ∈ primes N, I n p (point n i)*wt n N i := by
    rw [← add_mul,← sum_mul,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (wt_nn ..)
    unfold obs
    linarith only [baseline hN hz,totalHits_upper hn (mem_range.mp hi) (N:=N)]
  have ht := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_comm (s:=range H)] at ht
  have hm := mass_misses hN hn hy hf
  unfold weighted
  have hi : (∑ p ∈ primes N, ∑ i ∈ range H, I n p (point n i)*wt n N i) ≤
      (H:ℝ)*B N*(0.501*(Real.log N)^2) + (primes N).card*(4*K N) :=
    internal_total n H hN hz
  linarith only [hm,ht,hi]

theorem wt_sum (n H : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    6 * H * B N * (Real.log N)^2 ≤ (∑ i ∈ range H, wt n N i) + K N := by
  have hs : 6*B N*(Real.log N)^2 ≤ second (primes N) (W N) := by
    apply le_of_mul_le_mul_left _ (B_pos N)
    linarith only [second_lower hn hz,first_square N (W N)]
  have ht := (abs_le.mp ((approx_F n (Subset.refl (primes N)) (W N)).2 (phase n) 2 H
    fun p hp => prime_odd hp)).1
  unfold wt point
  linarith only [ht,W_cost hn,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) H)]


theorem weighted_lower (hN : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (8.1 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ N^33) (hf : ¬GoalAt n) :
    0.93 * H * B N * (Real.log N)^2 ≤ weighted n N H := by
  have he : 100000*error N ≤ H*B N := calc
    _ ≤ 100000*B N*error N := by
      linarith only [mul_le_mul_of_nonneg_right (B_ge N) (error_pos N).le]
    _ ≤ H := error_bound hN hz hh
    _ ≤ H*B N := le_mul_of_one_le_right (by positivity) (B_ge N)
  have hi := mul_le_mul_of_nonneg_right he (sq_nonneg (Real.log N))
  have hj := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (primes N).card) (K_nn N)
  have hk := B_pos N
  linarith only [obs_raw hN hz hn hy hf,wt_sum n H hN hz,hi,hj,K_total hN,
    show 0 ≤ (H:ℝ)*B N*(Real.log N)^2 by positivity]

end
end SplitSieve

end A262954
