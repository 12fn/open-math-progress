import TransRec6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}

lemma raw_sum (a b : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, a d*total b (N/d) =
    total (fun n => ∑ d ∈ n.divisors, a d*b (n/d)) N := by
  induction N with
  | zero => simp [total_zero]
  | succ N ih =>
    have hd (d : ℕ) : a d*total b ((N+1)/d)=a d*total b (N/d)+
        (if d ∣ N+1 then a d*b ((N+1)/d) else 0) := by
      by_cases h : d ∣ N+1
      · rw [Nat.succ_div,if_pos h,if_pos h,total_step,mul_add]
      rw [Nat.succ_div,if_neg h,if_neg h,add_zero,add_zero]
    simp_rw [hd]
    rw [sum_add_distrib,sum_Icc_succ_top (by omega : 1≤N+1) (fun d => a d*total b (N/d)),
      Nat.div_eq_of_lt (Nat.lt_succ_self N),total_zero,mul_zero,add_zero,ih]
    have he : (Icc 1 (N+1)).filter (fun i => i ∣ N+1) = (N+1).divisors := by
      ext i
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      have hh (h : i ∣ N+1) := Nat.le_of_dvd (Nat.succ_pos N) h
      have hi (h : i ∣ N+1) := Nat.pos_of_dvd_of_pos h (Nat.succ_pos N)
      constructor
      · exact fun h => ⟨h.2,by omega⟩
      exact fun h => ⟨⟨hi h.1,hh h.1⟩,h.1⟩
    rw [← sum_filter,he,total_step]

lemma total_conv (f g : ArithmeticFunction ℝ) (N : ℕ) :
    total (⇑(f*g)) N=∑ i ∈ Icc 1 N, f i*total g (N/i) := by
  rw [raw_sum]
  exact sum_congr rfl (fun n _ => conv f g n)

noncomputable def H (f : ArithmeticFunction ℝ) (N : ℕ) :=
  total (fun n => f n/n) N

lemma H_conv (f g : ArithmeticFunction ℝ) (N : ℕ) :
    H (f*g) N=∑ i ∈ Icc 1 N, f i/i*H g (N/i) := by
  unfold H
  rw [raw_sum]
  apply sum_congr rfl
  intro n hn
  dsimp only
  rw [conv,Finset.sum_div]
  apply sum_congr rfl
  intro d hd
  rw [div_mul_div_comm,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

end FourSquareRefinement.Transfer
