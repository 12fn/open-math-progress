import R3ad
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}
variable {m r : ℕ} {f : ℕ → ℝ} {T : ℝ} {S : Finset ℕ}

theorem ramp_support (hN : 0 < N) (hd : d ∈ (primes N).powerset)
    (he : e ∈ (primes N).powerset) (h : ramp (Real.log N) d * ramp (Real.log N) e ≠ 0) :
    modulus (d ∪ e) ≤ N^2 := by
  have h₁ : height d ≤ Real.log N := le_of_not_gt fun hx => h (by
    rw [ramp,max_eq_right (by linarith),zero_mul])
  have h₂ : height e ≤ Real.log N := le_of_not_gt fun hx => h (by
    unfold ramp; rw [max_eq_right (sub_nonpos.mpr hx.le),mul_zero])
  have hs := mem_powerset.mp hd
  have ht := mem_powerset.mp he
  have hl : height (d ∪ e) ≤ 2*Real.log N := by
    have heq : height (d ∪ e) + height (d ∩ e) = height d + height e := sum_union_inter ..
    have hi := hpos (N:=N) (mem_powerset.mpr (show d ∩ e ⊆ primes N from inter_subset_left.trans hs))
    linarith
  have hu := union_subset hs ht
  have hv : Real.log (modulus (d ∪ e)) ≤ Real.log (N^2:ℕ) := by
    rw [← height_log hu,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    exact hl
  have hp : 0 < ((modulus (d ∪ e)):ℝ) := by exact_mod_cast mod_pos hu
  exact_mod_cast (Real.log_le_log_iff hp (by positivity)).mp hv

theorem ramp_row_pair (h : OnRows N H (N^2) f T) (ht : 0 ≤ T)
    (hn : 0 < N) (n : ℕ) (hd : d ∈ (primes N).powerset) (he : e ∈ (primes N).powerset) :
    |ramp (Real.log N) d * ramp (Real.log N) e *
      ∑ i ∈ range H, Yd n d (point n i) * Yd n e (point n i) * f i| ≤
      price d e * ((Real.log N)^2*T) := by
  have ha := (price_pos (Subset.refl (primes N)) hd he).le
  by_cases hw : ramp (Real.log N) d * ramp (Real.log N) e = 0
  · rw [hw,zero_mul,abs_zero]
    exact mul_nonneg ha (by positivity)
  have hs := union_subset (mem_powerset.mp hd) (mem_powerset.mp he)
  have hm : RowsOn H 1 f T (d ∪ e) := by
    refine ⟨fun _ _ => Nat.coprime_one_right _,fun s hsub => ?_⟩
    rw [mul_one]
    exact h s (hsub.trans hs) ((mod_mono hs hsub).trans (ramp_support hn hd he hw))
  have hh := rows_pair n ht hs hm (mem_powerset.mpr (show d ⊆ d ∪ e from subset_union_left))
    (mem_powerset.mpr (show e ⊆ d ∪ e from subset_union_right)) 0 (by decide)
  simp only [row,Nat.mod_one,filter_true,Nat.cast_one,div_one] at hh
  have hl := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ N)
  have hu : |ramp (Real.log N) d * ramp (Real.log N) e| ≤ (Real.log N)^2 := by
    unfold ramp
    rw [abs_of_nonneg (mul_nonneg (le_max_right ..) (le_max_right ..)),sq]
    exact mul_le_mul (max_le (sub_le_self _ (hpos hd)) hl)
      (max_le (sub_le_self _ (hpos he)) hl) (le_max_right ..) hl
  rw [abs_mul]
  exact le_trans (mul_le_mul hu hh (abs_nonneg _) (sq_nonneg _)) (le_of_eq (by ring))


theorem ramp_rows_bound (h : OnRows N H (N^2) f T) (ht : 0 ≤ T)
    (hn : 0 < N) (n : ℕ) :
    |∑ i ∈ range H, f i * sqRamp n N i| ≤ B N ^ 8 * ((Real.log N)^2*T) := by
  let w := ramp (Real.log N)
  have he : (∑ i ∈ range H, f i * sqRamp n N i) =
      ∑ d ∈ (primes N).powerset, ∑ e ∈ (primes N).powerset, w d * w e *
        ∑ i ∈ range H, Yd n d (point n i) * Yd n e (point n i) * f i := by
    simp only [w,sqRamp,F,sq,sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ (mul_le_mul_of_nonneg_right (price_sum N) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e he => ramp_row_pair h ht hn n hd he)

theorem signed_bound (h : OnRows N H (N^3) (J n N) T) (ht : 0 ≤ T)
    (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    |signedTotal n N H| ≤ B N ^ 8 * ((Real.log N)^2 * (6*Real.log N*T)) := by
  have hp : 0 < Real.log N := by linarith [D_ge]
  exact ramp_rows_bound (mask_rows h ht hn hz n) (by positivity) hn n


theorem solve_signed {k : ℕ} (hN : 1 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ N^k) (hk : 2^k ≤ N)
    (hr : OnRows N H (N^3) (J n N) (H/(1000*Real.log N*B N^7))) : GoalAt n := by
  by_contra hf
  have hb := B_pos N
  have hH := (Real.exp_pos _).trans_le hh
  have ht : 0 < Real.log N := by linarith [D_ge]
  have hw := (abs_le.mp (signed_bound hr (by positivity) (by omega) (by linarith [D_ge]))).1
  have he : B N ^ 8 * ((Real.log N)^2 * (6*Real.log N*(H/(1000*Real.log N*B N^7)))) =
      0.006 * H * B N * (Real.log N)^2 := by
    field_simp
    ring
  rw [he] at hw
  linarith only [hw,signed_upper hN hz hn hh hy hk hf,
    show 0 < (H:ℝ)*B N*(Real.log N)^2 by positivity]

theorem signed_row_failure {k : ℕ} (hN : 1 < N) (hz : 2000000*D ≤ Real.log N)
    (hn : (2*H)^4 ≤ n) (hh : Real.exp (3.02 * Real.log N) ≤ H)
    (hy : 8*n+1 ≤ N^k) (hk : 2^k ≤ N) (hf : ¬GoalAt n) :
    ∃ s ⊆ primes N, modulus s ≤ N^3 ∧ ∃ r < modulus s,
      (H:ℝ)/(1000*Real.log N*B N^7)/modulus s <
      |∑ i ∈ range H with i%modulus s=r, J n N i| := by
  have hm : ¬OnRows N H (N^3) (J n N) (H/(1000*Real.log N*B N^7)) :=
    fun h => hf (solve_signed hN hz hn hh hy hk h)
  unfold OnRows Rows row at hm
  push Not at hm
  exact hm

end
end SplitSieve

end A262954
