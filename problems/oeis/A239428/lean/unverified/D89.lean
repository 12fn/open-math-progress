import D88
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem scaled_bounds (hn : 0 < n) {k : ℕ} (hk : 0 < k) (hk' : k ≤ 30) :
    let F := (k:ℝ)*n*(log k+log n)-k*n+1
    F ≤ L (k*n) ∧ L (k*n) ≤ F + log ↑(30*n:ℕ) := by
  have h := factorial_bounds (Nat.mul_pos hk hn)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
  refine ⟨h.1,h.2.trans (add_le_add_right ?_ _)⟩
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_right n hk')

theorem A_bounds (ht : 0 < t) (hd : 30 ∣ t) :
    13/10*(t:ℝ)*log 2 - 1 - 3*log t ≤ A t ∧
    A t ≤ 4/3*(t:ℝ)*log 2 + 2*log t := by
  obtain ⟨n,rfl⟩ := hd
  have hn : 0 < n := by omega
  have h₁ := scaled_bounds hn (by decide : 0 < 30) le_rfl
  have h₂ := scaled_bounds hn (by decide : 0 < 15) (by decide)
  have h₃ := scaled_bounds hn (by decide : 0 < 10) (by decide)
  have h₄ := scaled_bounds hn (by decide : 0 < 6) (by decide)
  have h₅ := scaled_bounds hn (by decide : 0 < 1) (by decide)
  have h₆ := mul_le_mul_of_nonneg_left fixed_constant.1 (Nat.cast_nonneg (α:=ℝ) n)
  have h₇ := mul_le_mul_of_nonneg_left fixed_constant.2 (Nat.cast_nonneg (α:=ℝ) n)
  rw [A,show 30*n/2=15*n by omega,show 30*n/3=10*n by omega,show 30*n/5=6*n by omega,
    show 30*n/30=n by omega]
  norm_num at h₁ h₂ h₃ h₄ h₅ ⊢
  constructor <;> linarith

theorem psi_short (n : ℕ) : psi n ≤ A n + psi (↑(n/6) : ℝ) := by
  rw [A_expand,psi_expand n 6 (by decide),psi,Nat.floor_natCast,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have ht := Nat.div_pos (mem_Ioc.mp hd).2 (mem_Ioc.mp hd).1
  rw [← add_mul]
  apply le_mul_of_one_le_left ArithmeticFunction.vonMangoldt_nonneg
  split
  · rcases w_cases (n/d) with h|h <;> linarith
  · rename_i h
    have hh := weight_lower ht
    rw [if_neg h,if_neg (by omega : ¬7 ≤ n/d),if_neg (by omega : ¬10 ≤ n/d)] at hh
    linarith

end

end A239428.Explicit
