import R3u
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {b k i : ℕ}

def window (N Y : ℕ) := primes Y \ primes N
def clean (n N H : ℕ) := {i ∈ range H | ∀ p ∈ primes N, ¬ p ∣ Sift.residual n i}
theorem clean_spec : i ∈ clean n N H ↔
    i < H ∧ ∀ p ∈ primes N, ¬ p ∣ Sift.residual n i := by
  simp only [clean,mem_filter,mem_range]

theorem live_clean (hn : (2*H)^4 ≤ n) : live n N H ⊆ clean n N H := by
  intro i hi
  obtain ⟨hl,hs⟩ := live_spec.mp hi
  refine clean_spec.mpr ⟨hl,fun p hp hd => hs p hp ((pad_spec n hp).1 ?_)⟩
  exact (residue_divides (mem_primes.mp hp).1 (phase_spec hn hl).1).mpr hd

def hits (n Y N i : ℕ) :=
  ∑ p ∈ window N Y, if p ∣ Sift.residual n i then (1:ℝ) else 0

theorem log_61 : Real.log 6.1 ≤ 1.82 := by
  have he := Real.log_le_log (by norm_num : (0:ℝ) < (6.1)^8)
    (by norm_num : (6.1:ℝ)^8 ≤ 2^21)
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at he
  linarith only [he,Real.log_two_lt_d9]

theorem reciprocal_window {Y : ℕ} (hN : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hy : Real.log Y ≤ 6.1*Real.log N) :
    ∑ p ∈ window N Y, (1:ℝ)/p ≤ 0.911 := by
  rcases le_total Y N with h|h
  · rw [window,sdiff_eq_empty_iff_subset.mpr (primes_mono h),sum_empty]
    norm_num
  have ht : 0 < Real.log N := by linarith [D_ge]
  have hl := ht.trans_le (Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast h : (N:ℝ) ≤ Y))
  have he := Real.log_le_log hl hy
  rw [Real.log_mul (by norm_num) ht.ne'] at he
  have hc : 2*C/Real.log N ≤ 0.00002 := by
    rw [div_le_iff₀ ht]
    unfold D at hz; linarith
  have hw : 2* (∑ p ∈ window N Y, (1:ℝ)/p) = R Y - R N := by
    rw [R,R,← sum_sdiff_eq_sub (primes_mono h),mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold g; ring
  linarith only [he,hc,hw,log_61,R_bound hN ht h]

theorem hits_nn (n Y N i : ℕ) : 0 ≤ hits n Y N i :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem hits_of_miss {Y : ℕ} (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ Y^2)
    (hi : i ∈ clean n N H) (hf : ¬ ∃ y, P n (point n i) y) :
    1 ≤ hits n Y N i := by
  obtain ⟨hx,h₀⟩ := phase_spec hn (clean_spec.mp hi).1
  obtain ⟨p,hp⟩ := ((obstruction_iff hx h₀).mp hf).2
  obtain ⟨ht,_,hd,hs⟩ := obstruct_bound hp
  obtain ⟨_,h₁,h₂⟩ := hp.1
  have ho := odd_dvd (by omega : (8*(n-(phase n+2*i)^4)+1)%2=1) hd
  have hm : p%4=3 := by omega
  have hl : p ≤ Y := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    omega
  have hw : p ∈ window N Y := mem_sdiff.mpr ⟨mem_primes.mpr ⟨ht,hm,hl⟩,fun h =>
    (clean_spec.mp hi).2 p h hd⟩
  unfold hits
  apply le_trans _ (single_le_sum (fun q _ => by split <;> norm_num) hw)
  exact le_of_eq (if_pos (show p ∣ Sift.residual n i from hd)).symm


def excess (n N H Y : ℕ) :=
  ∑ p ∈ window N Y, ∑ i ∈ clean n N H,
    ((if p ∣ Sift.residual n i then (1:ℝ) else 0)-1/p)

theorem excess_sum (n N H Y : ℕ) : excess n N H Y =
    (∑ i ∈ clean n N H, hits n Y N i) - (clean n N H).card *
      ∑ p ∈ window N Y, (1:ℝ)/p := by
  unfold excess hits
  rw [sum_comm]
  simp_rw [sum_sub_distrib]
  rw [sum_const,nsmul_eq_mul]

theorem excess_lower {Y : ℕ} (hN : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hy : 8*n+1 ≤ Y^2) (hu : Real.log Y ≤ 6.1*Real.log N)
    (hf : ¬GoalAt n) : 0.089 * (clean n N H).card ≤ excess n N H Y + 1 := by
  obtain ⟨t,hs,hc,hm⟩ := misses_subset (clean n N H) hf
  have ht : (t.card:ℝ) ≤ ∑ i ∈ clean n N H, hits n Y N i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hits_nn ..))
    apply le_trans _ (sum_le_sum (s:=t) fun i hi => hits_of_miss hn hy (hs hi) (hm i hi))
    simp
  have hc' : ((clean n N H).card:ℝ) ≤ (t.card:ℝ)+1 := by exact_mod_cast hc
  rw [excess_sum]
  linarith only [ht,hc',mul_le_mul_of_nonneg_left (reciprocal_window hN hz hu)
    (Nat.cast_nonneg (α:=ℝ) (clean n N H).card)]


theorem clean_lower (hN : 0 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H) :
    0.09 * H ≤ (clean n N H).card * B N := by
  apply le_trans (live_high n hN hz hh)
  apply mul_le_mul_of_nonneg_right _ (B_pos _).le
  exact_mod_cast card_le_card (live_clean hn)

theorem excess_bound {Y : ℕ} (hN : 0 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ Y^2) (hu : Real.log Y ≤ 6.1*Real.log N)
    (hf : ¬GoalAt n) : 0.007 * H ≤ excess n N H Y * B N := by
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have hb := B_pos N
  have he : 1000*B N ≤ H := by
    apply le_trans _ hh
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) hb.ne']
    linarith only [B_log hN ht,log_huge ht,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)]
  have hg := mul_le_mul_of_nonneg_right (excess_lower hN ht hn hy hu hf) hb.le
  linarith only [he,hg,clean_lower hN hz hn hh,Nat.cast_nonneg (α:=ℝ) H]

theorem score_test {Y : ℕ} (hN : 0 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ Y^2) (hu : Real.log Y ≤ 6.1*Real.log N)
    (he : excess n N H Y * Real.exp (9*C) * Real.log N < 0.007 * H) :
    GoalAt n := by
  by_contra hf
  have hh' := excess_bound hN hz hn hh hy hu hf
  have hp := (Real.exp_pos _).trans_le hh
  have ha : 0 < excess n N H Y := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) hh') (B_pos _).le
  have ht : 100000*D ≤ Real.log N := by linarith [D_ge]
  have hm := mul_le_mul_of_nonneg_left (B_logarithmic (show 2 ≤ N by
    have := N_large hN ht; omega)) ha.le
  linarith only [he,hh',hm]

end
end SplitSieve

end A262954
