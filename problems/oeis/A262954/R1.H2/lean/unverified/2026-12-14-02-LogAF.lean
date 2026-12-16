import Reindexed

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}
abbrev AF := ArithmeticFunction ℝ
variable {f f₁ f₂ f₃ : AF}

def makeAF (F : ℕ → ℕ → ℝ) : AF :=
  ⟨fun n => if n=0 then 0 else n.factorization.prod F,by simp⟩

theorem af_eval (hn : n≠0) (F : ℕ → ℕ → ℝ) : makeAF F n = n.factorization.prod F :=
  if_neg hn

theorem af_mult (F : ℕ → ℕ → ℝ) : (makeAF F).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [af_eval], fun {m n} hm hn hc => ?_⟩
  rw [af_eval (mul_ne_zero hm hn),af_eval hm,af_eval hn,Nat.factorization_mul_of_coprime hc,
    Finsupp.prod_add_index_of_disjoint]
  exact hc.disjoint_primeFactors

theorem af_pow (hp : p.Prime) (hk : 0<k) (F : ℕ → ℕ → ℝ) :
    makeAF F (p^k) = F p k := by
  rw [af_eval (pow_ne_zero _ hp.ne_zero),hp.factorization_pow,Finsupp.prod,
    Finsupp.support_single_ne_zero _ hk.ne',prod_singleton,Finsupp.single_eq_same]

theorem conv_pow (hp : p.Prime) (f₁ f₂ : AF) (k : ℕ) :
    (f₁*f₂) (p^k) = ∑ j∈range (k+1), f₁ (p^j)*f₂ (p^(k-j)) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => f₁ a*f₂ b),
    Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j hj
  rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hj)) hp.pos]

theorem extend_af (h₁ : f₁.IsMultiplicative) (h₂ : f₂.IsMultiplicative)
    (he : ∀ p k : ℕ, p.Prime → (0<k) → f₁ (p^k)=f₂ (p^k)) : f₁=f₂ := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ h₁ _ h₂).mpr
  intro p k hp
  rcases Nat.eq_zero_or_pos k with hk|hk
  · rw [hk,pow_zero,h₁.1,h₂.1]
  exact he p k hp hk

theorem af_nonneg (hf : f.IsMultiplicative)
    (hh : ∀ p k : ℕ, p.Prime → 0<k → 0≤f (p^k)) (n : ℕ) : 0≤f n := by
  by_cases hn : n=0
  · simp [hn]
  rw [hf.multiplicative_factorization f hn,Finsupp.prod]
  apply prod_nonneg
  intro p hp
  exact hh _ _ (Nat.prime_of_mem_primeFactors hp) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))

end
end A262954.LogMean

