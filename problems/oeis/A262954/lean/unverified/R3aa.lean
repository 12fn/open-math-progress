import R3z
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {m r : ℕ} {f : ℕ → ℝ} {T : ℝ} {S : Finset ℕ}

def Regular (n N H : ℕ) (T : ℝ) :=
  ∀ s ⊆ primes N, modulus s ≤ N^7 → Rows H (modulus s) (obs n N) T

theorem regular_pair (h : Regular n N H T) (ht : 0 ≤ T)
    (hn : 0 < N) (hd : d ∈ (primes N).powerset) (he : e ∈ (primes N).powerset) :
    |W N d * W N e *
      ∑ i ∈ range H, Yd n d (point n i) * Yd n e (point n i) * obs n N i| ≤
      price d e * (U N ^2*T) := by
  have ha := (price_pos (Subset.refl (primes N)) hd he).le
  by_cases hw : W N d * W N e = 0
  · rw [hw,zero_mul,abs_zero]
    exact mul_nonneg ha (by positivity)
  have hs := union_subset (mem_powerset.mp hd) (mem_powerset.mp he)
  have hm : RowsOn H 1 (obs n N) T (d ∪ e) := by
    refine ⟨fun _ _ => Nat.coprime_one_right _,fun s hsub => ?_⟩
    rw [mul_one]
    exact h s (hsub.trans hs) ((mod_mono hs hsub).trans (support_le hn hd he hw))
  have hh := rows_pair n ht hs hm (mem_powerset.mpr (show d ⊆ d ∪ e from subset_union_left))
    (mem_powerset.mpr (show e ⊆ d ∪ e from subset_union_right)) 0 (by decide)
  simp only [row,Nat.mod_one,filter_true,Nat.cast_one,div_one] at hh
  have hu : |W N d * W N e| ≤ U N^2 := by
    rw [abs_of_nonneg (mul_nonneg (W_nonneg ..) (W_nonneg ..)),sq]
    exact mul_le_mul (W_le hn hd) (W_le hn he) (W_nonneg ..) (U_nn hn)
  rw [abs_mul]
  exact le_trans (mul_le_mul hu hh (abs_nonneg _) (sq_nonneg _)) (le_of_eq (by ring))

theorem weighted_expansion (n N H : ℕ) :
    weighted n N H =
    ∑ d ∈ (primes N).powerset, ∑ e ∈ (primes N).powerset, W N d * W N e *
      ∑ i ∈ range H, Yd n d (point n i) * Yd n e (point n i) * obs n N i := by
  simp only [weighted,wt,F,sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
  ring


theorem regular_bound (h : Regular n N H T) (ht : 0 ≤ T) (hn : 0 < N) :
    weighted n N H ≤ B N ^ 8 * (U N ^2*T) := by
  rw [weighted_expansion]
  apply le_trans _ (mul_le_mul_of_nonneg_right (price_sum N) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [sum_mul]
  exact sum_le_sum fun e he => (le_abs_self _).trans (regular_pair h ht hn hd he)

theorem solve_regular (hN : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (8.1 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ N^33)
    (hr : Regular n N H (H/(20*B N^7))) : GoalAt n := by
  by_contra hf
  have hb := B_pos N
  have hH := (Real.exp_pos _).trans_le hh
  have ht : 0 < Real.log N := by linarith [D_ge]
  have hw := regular_bound hr (by positivity) hN
  have he : B N ^ 8 * (U N ^ 2 * (H/(20*B N^7))) =
      0.6125 * H * B N * (Real.log N)^2 := by
    unfold U
    field_simp
    ring
  rw [he] at hw
  linarith only [hw,weighted_lower hN hz hn hh hy hf,
    show 0 < (H:ℝ)*B N*(Real.log N)^2 by positivity]



theorem log_height (hN : 0 < N) (hh : Real.log (8*(n:ℝ)+1) ≤ 32.5*Real.log N) :
    8*n+1 ≤ N^33 := by
  have ht : Real.log (8*(n:ℝ)+1) ≤ Real.log ((N:ℝ)^33) := by
    rw [Real.log_pow,Nat.cast_ofNat]
    linarith only [hh,Real.log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N)]
  have he := (Real.log_le_log_iff (by positivity) (by positivity)).mp ht
  exact_mod_cast he

theorem row_failure (hn : radius ⌈Real.exp (100000*D)⌉₊ ≤ n) (hf : ¬GoalAt n) :
    ∃ b : ℕ, 0 < b ∧ 100000*D ≤ Real.log (b^10:ℕ) ∧ radius b ≤ n ∧ n < radius (b+1) ∧
      ∃ s ⊆ primes (b^10), modulus s ≤ b^70 ∧ ∃ r < modulus s,
        (↑(b^81:ℕ):ℝ)/(20*B (b^10)^7)/modulus s <
        |∑ i ∈ range (b^81) with i%modulus s=r, obs n (b^10) i| := by
  obtain ⟨b,hb,hz,hl,hu⟩ := failure_scale hn
  have ht := log_height (pow_pos hb 10) (radius_log hb hz hu)
  have hm : ¬ Regular n (b^10) (b^81) ((↑(b^81:ℕ):ℝ)/(20*B (b^10)^7)) :=
    fun h => hf (solve_regular (pow_pos hb 10) hz hl (exponent hb).le ht h)
  unfold Regular Rows at hm
  push Not at hm
  obtain ⟨s,hs,hh,r,hr,he⟩ := hm
  rw [← pow_mul] at hh
  exact ⟨b,hb,hz,hl,hu,s,hs,hh,r,hr,he⟩

end
end SplitSieve

end A262954
