import R3n
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section
variable {p N H n : ℕ} {d e : Finset ℕ}

def loss (n N H p : ℕ) := ∑ i ∈ live n N H, I n p (point n i)

theorem loss_square (n N H p : ℕ) (u : ℝ) :
    loss n N H p * G N u^2 ≤
    ∑ i ∈ range H, I n p (point n i) * F n (primes N) (short u) (point n i)^2 := by
  rw [loss,sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show live n N H ⊆ range H from filter_subset ..)
    (fun i _ _ => mul_nonneg (I_nn ..) (sq_nonneg _)))
  refine sum_le_sum fun i hi => ?_
  rw [F_free (live_spec.mp hi).2,first_short]

theorem loss_bound (n H : ℕ) (hn : 0 < N) (hp : p ∈ band N) :
    loss n N H p * G N (level N p)^2 ≤
       (H:ℝ)*(g p*G N (level N p)) + 2*error N*g p := by
  have hc : ∀ q ∈ insert p (primes N), q.Coprime 2 := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact prime_odd (band_bounds hn hp).1
    · exact prime_odd hq
  have h := (abs_le.mp ((approx_F_external n hn hp (short (level N p))).2 (phase n) 2 H hc)).2
  rw [second_short] at h
  apply le_trans (loss_square ..)
  unfold point
  linarith only [h,cost_short hn hp]


theorem loss_fee (n : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (8.1 * Real.log N) ≤ H) (hp : p ∈ band N) :
    fee N p * loss n N H p * B N ≤
      (1.26*H)*(g p * max (4*Real.log N) (fee N p)) + (0.00014*Real.log N*H)*g p := by
  have hpt := (g_range (band_bounds hn hp).1).1
  have ht : 0 < Real.log N := by linarith [log_huge hz]
  obtain ⟨hf,hu,hl⟩ := fee_bounds hn hp
  have hg : 1 ≤ G N (level N p) := G_ge (by linarith) N
  have hgp := zero_lt_one.trans_le hg
  have he := mul_le_mul hu (error_bound hn hz hh)
    (mul_nonneg (mul_nonneg (by norm_num) (B_pos _).le) (error_pos _).le) (by positivity)
  have hk := mul_le_mul_of_nonneg_right he hpt.le
  have hi := le_mul_of_one_le_right
    (show 0 ≤ 0.00014*Real.log N*(H:ℝ)*g p by positivity) (one_le_pow₀ hg (n:=2))
  have hm := mul_le_mul_of_nonneg_right (fee_B hn hz hp)
    (show 0 ≤ (H:ℝ)*g p*G N (level N p) by positivity)
  have hs := mul_le_mul_of_nonneg_left (loss_bound n H hn hp) (mul_nonneg hf (B_pos N).le)
  apply le_of_mul_le_mul_right _ (pow_pos hgp 2)
  linarith only [hk,hi,hs,hm]


def debt (n N i : ℕ) := ∑ p ∈ band N, fee N p * I n p (point n i)

def good (n N H : ℕ) := {i ∈ live n N H | debt n N i < 15.5 * Real.log N}

theorem debt_nn (n i : ℕ) (hn : 0 < N) : 0 ≤ debt n N i :=
  sum_nonneg fun p hp => mul_nonneg (fee_bounds hn hp).1 (I_nn ..)

theorem total_debt (n : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (8.1 * Real.log N) ≤ H) :
    (∑ i ∈ live n N H, debt n N i)*B N ≤ 13.71*Real.log N*H := by
  have h := sum_le_sum fun p hp => loss_fee n hn hz hh hp
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  unfold debt
  rw [sum_comm,sum_mul]
  simp_rw [← mul_sum]
  apply le_trans h
  have ht : 0 < Real.log N := by linarith [log_huge hz]
  have he := mul_le_mul_of_nonneg_left (band_main hn hz) (show 0 ≤ 1.26*(H:ℝ) by positivity)
  have hf := mul_le_mul_of_nonneg_left (R_eight hn hz)
    (show 0 ≤ 0.00014*Real.log N*(H:ℝ) by positivity)
  linarith only [he,hf,show 0 ≤ Real.log N*(H:ℝ) by positivity]

theorem good_raw (n H : ℕ) (hn : 0 < N) :
    (live n N H).card * (15.5*Real.log N) ≤
      (good n N H).card * (15.5*Real.log N) + ∑ i ∈ live n N H, debt n N i := by
  have he (i : ℕ) (_ : i ∈ live n N H) :
      15.5*Real.log N ≤
      (if debt n N i < 15.5*Real.log N then 15.5*Real.log N else 0) + debt n N i := by
    split <;> linarith [debt_nn n i hn]
  have h := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  exact h

theorem good_lower (n : ℕ) (hn : 0 < N) (hz : 100000*D ≤ Real.log N)
    (hh : Real.exp (8.1 * Real.log N) ≤ H) :
    0.025 * H ≤ (good n N H).card * B N := by
  have ht : 0 < Real.log N := by linarith [log_huge hz]
  have h₁ := mul_le_mul_of_nonneg_right (good_raw n H hn) (B_pos N).le
  have h₂ := mul_le_mul_of_nonneg_right (live_lower n hn hz hh) ht.le
  apply le_of_mul_le_mul_right _ ht
  linarith only [h₁,h₂,total_debt n hn hz hh,show 0 ≤ Real.log N*(H:ℝ) by positivity]

end
end SplitSieve

end A262954
