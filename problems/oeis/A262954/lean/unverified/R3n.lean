import R3m
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

def point (n i : ℕ) := phase n + 2*i
def live (n N H : ℕ) := survivors (padded n) (primes N) (phase n) 2 H

theorem live_spec {i : ℕ} :
    i ∈ live n N H ↔ i < H ∧ ∀ p ∈ primes N, point n i%p ∉ padded n p := by
  simp only [live,survivors,mem_filter,mem_range,point]

theorem prime_odd (hp : p ∈ primes N) : p.Coprime 2 :=
  (Nat.coprime_primes (mem_primes.mp hp).1 Nat.prime_two).mpr
    (by have := (mem_primes.mp hp).2.1; omega)

theorem I_nn (n p x : ℕ) : 0 ≤ I n p x := by unfold I; split <;> norm_num

theorem point_lower (n N x : ℕ) (w : Weight) :
    F n (primes N) w x^2 ≤
    (if ∀ p ∈ primes N, x%p ∉ padded n p then first (primes N) w^2 else 0) +
      ∑ p ∈ primes N, I n p x * F n (primes N) w x^2 := by
  have hn (p : ℕ) (_ : p ∈ primes N) := mul_nonneg (I_nn n p x) (sq_nonneg (F n (primes N) w x))
  split
  next h =>
    apply le_add_of_le_of_nonneg _ (sum_nonneg hn)
    exact le_of_eq (by rw [F_free h])
  next h =>
    push Not at h
    obtain ⟨p,hp,he⟩ := h
    rw [zero_add]
    apply le_trans _ (single_le_sum hn hp)
    rw [I,if_pos he,one_mul]

theorem sample_lower (n N H : ℕ) (w : Weight) :
    (∑ i ∈ range H, F n (primes N) w (point n i)^2) ≤
    (live n N H).card * first (primes N) w^2 +
    ∑ p ∈ primes N, ∑ i ∈ range H, I n p (point n i) * F n (primes N) w (point n i)^2 := by
  have h := sum_le_sum (s:=range H) fun i _ => point_lower n N (point n i) w
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_comm (s:=range H)] at h
  exact h


theorem internal_point (n H : ℕ) (hn : 0 < N) (hp : p ∈ primes N) :
    (∑ i ∈ range H, I n p (point n i) * F n (primes N) (W N) (point n i)^2) ≤
      (H:ℝ)*B N*(g p*(Real.log p)^2) + 4*K N := by
  have h := (abs_le.mp ((approx_F_internal n hp (W N)).2 (phase n) 2 H
    fun _ hq => prime_odd hq)).2
  have hm := mul_le_mul_of_nonneg_left (diffW_second hp)
    (show 0 ≤ (H:ℝ)*g p from mul_nonneg (by positivity) (g_range hp).1.le)
  unfold point
  linarith only [h,hm,diffW_cost hn hp]

theorem internal_total (n H : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    (∑ p ∈ primes N, ∑ i ∈ range H, I n p (point n i) * F n (primes N) (W N) (point n i)^2) ≤
      (H:ℝ)*B N*(0.501*(Real.log N)^2) + (primes N).card*(4*K N) := by
  apply le_trans (sum_le_sum fun p hp => internal_point n H hn hp)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Q_square hn hz)
    (mul_nonneg (by positivity) (B_pos N).le)) le_rfl


theorem live_raw (n H : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N) :
    (H:ℝ)*second (primes N) (W N) ≤
      (live n N H).card * first (primes N) (W N)^2 +
      (H:ℝ)*B N*(0.501*(Real.log N)^2) + 62*(Real.log N)^2*error N := by
  have h := (abs_le.mp ((approx_F n (Subset.refl (primes N)) (W N)).2 (phase n) 2 H
    fun _ hq => prime_odd hq)).1
  change -(cost (primes N) (W N)^2) ≤
    (∑ i ∈ range H, F n (primes N) (W N) (point n i)^2) - _ at h
  linarith only [h,sample_lower n N H (W N),internal_total n H hn hz,W_cost hn,K_total hn]

theorem live_lower (n : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (8.1 * Real.log N) ≤ H) :
    0.91 * H ≤ (live n N H).card * B N := by
  have hp := B_pos N
  have ht : 0 < Real.log N := by linarith [log_huge hz]
  have hf : 0 < first (primes N) (W N) :=
    lt_of_lt_of_le (by positivity) (first_lower hn hz)
  have he : 100000*B N * error N ≤ H*(B N)^2 :=
    (error_bound hn hz hh).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (B_ge _)))
  have ha := mul_le_mul_of_nonneg_right he (sq_nonneg (Real.log N))
  have hb := mul_le_mul_of_nonneg_left (live_raw n H hn hz) hp.le
  have hc := mul_le_mul_of_nonneg_left (first_square N (W N)) (Nat.cast_nonneg (α:=ℝ) H)
  have hd := mul_le_mul_of_nonneg_left (second_lower hn hz) (Nat.cast_nonneg (α:=ℝ) H)
  apply le_of_mul_le_mul_right _ (pow_pos hf 2)
  linarith only [ha,hb,hc,hd,show 0 ≤ (H:ℝ)*B N^2*(Real.log N)^2 by positivity]

end
end SplitSieve

end A262954
