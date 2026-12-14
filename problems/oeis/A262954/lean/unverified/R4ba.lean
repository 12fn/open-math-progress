import R4az
open OMA.S_oeis_a262954
namespace A262954
namespace Explicit
open Finset Sift Bilinear LowFreq
open SplitSieve (live live_spec point padded pad_spec primes mem_primes modulus)
open RedLog (scale pool mem_pool pool_sub score model)
open A262954.Uniform (short short_mem roots)
open scoped Classical
noncomputable section
variable {p b n i j H X M q W A r m t : ℕ} {d S : Finset ℕ}

open RedLog (support amp support_mem support_le support_lt support_ps spectrum weighted
  thin tailSet peak)

theorem support_subset (n : ℕ) : support n 3 ⊆ indices n := by
  intro d hd
  exact short_mem.mpr ⟨(support_mem.mp hd).2.1,support_le hd⟩

theorem gap_eq (hd : d ∈ support n 3) :
    heightGap n d = scale n - SplitSieve.height d :=
  max_eq_left (sub_nonneg.mpr (support_mem.mp hd).2.2)

theorem amp_bound (hd : d ∈ support n 3) :
    min (heightGap n d) (5/24) ≤ amp n 3 d ∧ amp n 3 d ≤ heightGap n d := by
  rw [gap_eq hd]
  have ht := sub_nonneg.mpr (support_mem.mp hd).2.2
  exact ⟨Uniform.all_lower sdiff_subset ht n,Uniform.all_upper sdiff_subset ht n⟩

theorem amp_nn (_hd : d ∈ support n 3) : 0 ≤ amp n 3 d :=
  Uniform.all_nn sdiff_subset _ n

theorem constant_spectrum (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hs : safe n r)
    (hc : clear n H r) (ht : t < H) :
    spectrum n 3 r 3 t = -(model n 3:ℂ) := by
  have he : spectrum n 3 r 3 t = (RedLog.centered n 3 (r+3*t):ℂ) := by
    rw [RedLog.center_eq,Complex.ofReal_sum,RedLog.spectrum]
    refine sum_congr rfl fun d hd => ?_
    rw [Complex.ofReal_mul,RedLog.prod_line (by decide : 1 < 3) smooth_three (fits hn)
      (by omega : r+3*t < 6*H) (support_mem.mp hd).2.1,mul_comm]
  rw [he,RedLog.centered,score_zero hn hr hs hc ht,zero_sub,Complex.ofReal_neg]

theorem constant_weight (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hs : safe n r)
    (hc : clear n H r) (hw : 0 < W) (hq : q*(W-1) < H) :
    weighted Local.red n 3 r 3 W 1 q = -(model n 3:ℂ) := by
  rw [← RedLog.smear_spectrum]
  exact smear_const hw (fun _ ht => constant_spectrum hn hr hs hc ht) (by omega)


theorem amp_mass (hn : 0 < n) :
    ∑ d ∈ support n 3, amp n 3 d * (blocked n (modulus d)).card ≤
      ((8*n+1:ℕ):ℝ)^2 := by
  apply le_trans _ (gap_mass hn)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (support_subset n)
    (fun d hd _ => mul_nonneg (gap_bound hd).1 (Nat.cast_nonneg _)))
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (amp_bound hd).2 (Nat.cast_nonneg _)

theorem discard_primitive (hn : 0 < n) (hw : 0 < W) (r q : ℕ) :
    ‖weighted (tailSet W) n 3 r 3 W 1 q‖ ≤ ((8*n+1:ℕ):ℝ)^2*(1/2)^q := by
  apply le_trans (norm_sum_le ..)
  apply le_trans _ (mul_le_mul_of_nonneg_right (amp_mass hn) (by positivity : (0:ℝ) ≤ (1/2)^q))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  have he := RedLog.tail_block hw ((by decide : 1 < 3).trans (support_lt hd)) n 3 r 1 q
  rw [Nat.cast_one,one_mul] at he
  rw [_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (amp_nn hd),mul_assoc]
  exact mul_le_mul_of_nonneg_left he (amp_nn hd)

theorem force_peak (hp : 0 < n) (hn : (12*H)^4 ≤ n) (hr : r < 3+3*H) (hs : safe n r)
    (hc : clear n H r) (hw : 0 < W) (hq : q*(W-1) < H) (hd : 24*(8*n+1)^2 ≤ 2^q) :
    (peak n 3 r 3 W 1 q).re ≤ -1/6 := by
  have hh := (discard_primitive hp hw r q).trans (tiny hd)
  rw [← RedLog.split_weight,constant_weight hn hr hs hc hw hq] at hh
  have he := (abs_le.mp ((Complex.abs_re_le_norm _).trans hh)).1
  rw [Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at he
  unfold peak
  linarith only [he,Uniform.prediction_three hp]

theorem forced_primitive (hn : 1000000 < n) (hf : ¬GoalAt n) :
    ∃ r < 3+3*length n, safe n r ∧ ∀ W q, 0 < W → q*(W-1) < length n →
      24*(8*n+1)^2 ≤ 2^q → (peak n 3 r 3 W 1 q).re ≤ -1/6 := by
  obtain ⟨r,hr,hs,hc⟩ := two_lines hf (length n)
  exact ⟨r,hr,hs,fun _ _ => force_peak (by omega) (length_fits n) hr hs hc⟩

end
end Explicit


end A262954
