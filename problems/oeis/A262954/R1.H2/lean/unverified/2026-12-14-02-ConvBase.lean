import ConvRec

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem base_abs (n : ℕ) : |base n|=plus n := by
  by_cases hn : n=0
  · simp [hn]
  rw [base_mult.multiplicative_factorization _ hn,
    plus_mult.multiplicative_factorization _ hn,Finsupp.prod,Finsupp.prod,Finset.abs_prod]
  apply prod_congr rfl
  intro p hp
  have hr := Nat.prime_of_mem_primeFactors hp
  have hk := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [base_pow hr hk,plus_pow hr hk]
  split <;> simp [abs_mul]

theorem base_partial (hp : p.Prime) (ha : p%4=3) (k : ℕ) :
    ∑ j∈range (k+1),base (p^j) = (-1)^k := by
  induction k with
  | zero => rw [sum_range_one,pow_zero,pow_zero,base_mult.1]
  | succ k ih =>
    rw [sum_range_succ,ih,base_pow hp (Nat.succ_pos _),if_pos ha,pow_succ];ring

theorem base_inv : base*plus = 1 := by
  apply extend_af (base_mult.mul plus_mult) ArithmeticFunction.isMultiplicative_one
  intro p k hp hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [conv_const hp plus_mult.1 (fun i hi => plus_pow hp hi),base_pow hp hk,
    ArithmeticFunction.one_apply,if_neg (one_lt_pow₀ hp.one_lt hk.ne').ne']
  split
  · next ha => rw [base_partial hp ha,pow_succ];ring
  ring

theorem base_odd : base*oddId = signOdd := by
  apply extend_af (base_mult.mul odd_mult) sign_mult
  intro p k hp hk
  clear hk
  induction k with
  | zero => rw [pow_zero,ArithmeticFunction.mul_apply_one,base_mult.1,odd_one,sign_one,mul_one]
  | succ k ih =>
    rw [conv_step hp odd_one (fun i => by rw [pow_succ',odd_product_af]),
      ih,base_pow hp (Nat.succ_pos _),sign_pow,sign_pow,odd_apply,sign_res]
    split_ifs <;> first | omega | (rw [pow_succ]; ring1)

theorem base_all : base*allId=dyad*signOdd := by
  rw [← dyad_odd,mul_left_comm,base_odd]

end
end A262954.LogMean

