import NormBoth4
namespace FourSquareRefinement.Weight
open Finset Real
open scoped ArithmeticFunction
variable {N M d : ℕ}

noncomputable def total (g : ℕ → ℝ) (N : ℕ) := ∑ i ∈ Icc 1 N, g i

lemma total_zero (g : ℕ → ℝ) : total g 0=0 := by simp [total]
lemma total_step (g : ℕ → ℝ) (N : ℕ) : total g (N+1)=total g N+g (N+1) :=
  sum_Icc_succ_top (by omega) g

lemma div_step (g : ℕ → ℝ) (hg : ∀ d i : ℕ, g (d*i)=g d*g i) (N d : ℕ) :
    Λ d*g d*total g ((N+1)/d) =
      Λ d*g d*total g (N/d)+(if d ∣ N+1 then Λ d*g (N+1) else 0) := by
  rw [Nat.succ_div]
  by_cases h : d ∣ N+1
  · rw [if_pos h,if_pos h,total_step,mul_add]
    have hh := Nat.mul_div_cancel' h
    rw [Nat.succ_div,if_pos h] at hh
    rw [mul_assoc (Λ d) (g d) (g _),← hg,hh]
  simp [h]

lemma sum_div (g : ℕ → ℝ) (hg : ∀ d i : ℕ, g (d*i)=g d*g i) (N : ℕ) :
    ∑ d ∈ Icc 1 N, Λ d*g d*total g (N/d) = total (fun i => log i*g i) N := by
  induction N with
  | zero => simp [total_zero]
  | succ N ih =>
    simp_rw [div_step g hg]
    rw [sum_add_distrib,sum_Icc_succ_top (by omega : 1≤N+1) (fun d => Λ d*g d*total g (N/d)),
      Nat.div_eq_of_lt (Nat.lt_succ_self N),total_zero,mul_zero,add_zero,ih]
    have he : (Icc 1 (N+1)).filter (fun i => i ∣ N+1) = (N+1).divisors := by
      ext i
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      have hh (h : i ∣ N+1) := Nat.le_of_dvd (Nat.succ_pos N) h
      have hi (h : i ∣ N+1) := Nat.pos_of_dvd_of_pos h (Nat.succ_pos N)
      constructor
      · exact fun h => ⟨h.2,by omega⟩
      exact fun h => ⟨⟨hi h.1,hh h.1⟩,h.1⟩
    rw [← sum_filter,he,← sum_mul,ArithmeticFunction.vonMangoldt_sum,total_step]


end FourSquareRefinement.Weight
