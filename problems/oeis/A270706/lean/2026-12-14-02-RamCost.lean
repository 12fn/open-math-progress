import RamSharp
namespace A270706
open Finset
noncomputable section

lemma inverse_squares (K : ℕ) :
    ∑ d ∈ Icc 1 K, 1/((d:ℝ)^2) ≤ 2-2/((K:ℝ)+1) := by
  induction K with
  | zero => norm_num
  | succ k ih =>
    rw [show Icc 1 (k+1) = insert (k+1) (Icc 1 k) by ext; simp; omega,
      sum_insert (by simp)]
    push_cast
    have h : 1/((k:ℝ)+1)^2 ≤ 2/(k+1:ℝ)-2/(k+1+1:ℝ) := by
      field_simp; linarith
    linarith

theorem ramCost_sum {K : ℕ} (hk : 2 ≤ K) (n : ℕ) :
    ∑ q ∈ Icc 1 K, ramCost n q ≤ 2*K*penalty K := by
  unfold ramCost
  simp_rw [Nat.sum_divisorsAntidiagonal' (fun a b => ((rootsAt n a).card:ℝ) / b)]
  simp_rw [←Nat.sum_divisorsAntidiagonal (fun a b => ((rootsAt n b).card:ℝ) / a)]
  rw [hyperbola_sum K (fun d e => ((rootsAt n e).card:ℝ)/d)]
  have hp := penalty_pos hk
  calc
    _ ≤ ∑ d ∈ Icc 1 K, 1/((d:ℝ)^2)*(K*penalty K) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      rw [←sum_div]
      have h := root_sum hk (Nat.div_le_self K d) n
      apply le_trans (div_le_div_of_nonneg_right h (by positivity))
      have hh : ((K/d:ℕ):ℝ)*d ≤ K := by exact_mod_cast Nat.div_mul_le_self K d
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
    _ ≤ _ := by
      rw [←sum_mul,mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (inverse_squares K).trans
      exact sub_le_self _ (by positivity)

end
end A270706
