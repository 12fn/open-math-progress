import WeightBase4
namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

lemma psi_bound (N : ℕ) : ∑ d ∈ Icc 1 N, Λ d ≤ 6*(N:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (x:=(N:ℝ)) (by positivity)
  have hv : log 4≤2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma log_increment (N : ℕ) :
    (N:ℝ)*(log (N+1)-log N)≤1 := by
  by_cases h : N=0
  · simp [h]
  have hp : 0<(N:ℝ) := by positivity
  rw [← log_div (by positivity) hp.ne']
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (show 0<((N:ℝ)+1)/N by positivity)) hp.le
  refine ht.trans ?_
  rw [mul_sub,mul_div_cancel₀ _ hp.ne']
  linarith

lemma log_sums (N : ℕ) :
    (N:ℝ)*log N-N ≤ total (fun i => log i) N ∧
    total (fun i => log i) N ≤ (N:ℝ)*log N := by
  constructor
  · induction N with
    | zero => simp [total_zero]
    | succ n ih =>
      rw [total_step]
      push_cast
      linarith [log_increment n]
  unfold total
  have hs : ∀ i ∈ Icc 1 N, log i ≤ log N := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    exact Real.log_le_log (by exact_mod_cast ha : 0<(i:ℝ)) (by exact_mod_cast hb)
  simpa only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul] using sum_le_sum hs

lemma log_count (N : ℕ) :
    (∑ d ∈ Icc 1 N, Λ d*((N/d:ℕ):ℝ))=total (fun i => log i) N := by
  have h := sum_div (fun _ => 1) (by simp) N
  simpa [total] using h


end FourSquareRefinement.Weight
