import PC
namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem main_term {x : ℝ} (hx : 0 < x) :
    primitive x + primitive (x/30) - primitive (x/2) - primitive (x/3) -
      primitive (x/5) = x*constant := by
  unfold primitive constant
  rw [log_div hx.ne' (by norm_num),log_div hx.ne' (by norm_num),
    log_div hx.ne' (by norm_num),log_div hx.ne' (by norm_num),
    show (30:ℝ) = 2*3*5 by norm_num,log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  ring

theorem T_bound (hn : 30 ≤ n) :
    920/1000*n - 500 ≤ T n ∧ T n ≤ 923/1000*n + 500 := by
  have h (d : ℕ) (hd : 0 < d) (hd' : d ≤ 30) := abs_le.mp
    (L_approx hd (hd'.trans hn))
  have a := h 1 (by decide) (by decide)
  simp only [Nat.div_one,Nat.cast_one,div_one] at a
  have b := h 30 (by decide) (by decide)
  have c := h 2 (by decide) (by decide)
  have d := h 3 (by decide) (by decide)
  have e := h 5 (by decide) (by decide)
  push_cast at b c d e
  have hn' : (0:ℝ) < n := by positivity
  have ma := main_term hn'
  have u := log_linear (show 0 < (n:ℝ)+1 by positivity)
  have l := mul_le_mul_of_nonneg_left rate.1 hn'.le
  have r := mul_le_mul_of_nonneg_left rate.2 hn'.le
  unfold T
  constructor <;> linarith

theorem psi_lower (hn : 30 ≤ n) :
    920/1000*n - 500 ≤ ψ n := (T_bound hn).1.trans (psi_step n).1

theorem psi_upper (n : ℕ) : ψ n ≤ 111/100*n + 1000*log ((n:ℝ)+1) + 1000 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 30 ≤ n
    · have hu := ih (n/6) (by omega)
      have hd : (↑(n/6):ℝ) ≤ n/6 := by simpa using (Nat.cast_div_le (α:=ℝ) (m:=n) (n:=6))
      have : (0:ℝ) ≤ n := by positivity
      have ht : (2:ℝ)*(↑(n/6)+1) ≤ n+1 := by
        have h' : (30:ℝ) ≤ n := by exact_mod_cast h
        linarith
      have he := log_le_log (by positivity) ht
      rw [log_mul (by positivity) (by positivity)] at he
      linarith [(T_bound h).2,(psi_step n).2,Real.log_two_gt_d9]
    · have hn : (n:ℝ) < 30 := by exact_mod_cast Nat.lt_of_not_ge h
      have hl : log 4 ≤ 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
        push_cast
        linarith [Real.log_two_lt_d9]
      have hu := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
      have hlog := log_nonneg (show 1 ≤ (n:ℝ)+1 from le_add_of_nonneg_left (by positivity))
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]

end
end OMA.A274721.Gap.Primes
