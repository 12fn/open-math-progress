import PA
namespace OMA.A274721.Gap.Primes
noncomputable section
open Real Chebyshev
open scoped ArithmeticFunction
variable {n m Q : ℕ}

theorem psi_step (n : ℕ) : T n ≤ ψ n ∧ ψ n ≤ T n + ψ (↑(n/6) : ℝ) := by
  rw [sum_T,Chebyshev.psi,Chebyshev.psi,Nat.floor_natCast,Nat.floor_natCast]
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left
      ArithmeticFunction.vonMangoldt_nonneg (step_bound _).2.1
  · have e : Finset.Ioc 0 (n/6) = (Finset.Ioc 0 n).filter (fun i => i ≤ n/6) := by
      ext i
      simp only [Finset.mem_Ioc,Finset.mem_filter];omega
    rw [e,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hi
    split
    · exact le_add_of_nonneg_left (mul_nonneg (step_bound _).1
        ArithmeticFunction.vonMangoldt_nonneg)
    next h =>
      have hx : 1 ≤ n/i := (Nat.le_div_iff_mul_le h1).mpr (by omega)
      have hy : n/i < 6 := (Nat.div_lt_iff_lt_mul h1).mpr (by omega)
      rw [(step_bound _).2.2 hx hy,one_mul,add_zero]

def primitive (x : ℝ) := x*log x-x

theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    primitive y - primitive x ≤ (y-x)*log y := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at h
  unfold primitive
  linarith

theorem L_bound {m : ℕ} (h : 1 ≤ m) :
    primitive m ≤ L m ∧ L m ≤ primitive ((m:ℝ)+1)+1 := by
  induction m, h using Nat.le_induction with
  | base =>
    norm_num [primitive,L]
    linarith [Real.log_two_gt_d9]
  | succ m hm ih =>
    have hp : 0 < (m:ℝ) := by positivity
    have e : L (m+1) = L m + log ((m:ℝ)+1) := by
      rw [L,L,Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),
        Nat.cast_add,Nat.cast_one,add_comm]
    rw [e,Nat.cast_add,Nat.cast_one]
    have h₁ := tangent hp (show 0 < (m:ℝ)+1 by positivity)
    have h₂ := tangent (show 0 < (m:ℝ)+1+1 by positivity) (by positivity : 0 < (m:ℝ)+1)
    constructor <;> linarith

end
end OMA.A274721.Gap.Primes
