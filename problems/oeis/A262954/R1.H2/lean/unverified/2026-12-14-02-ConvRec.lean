import LogLocal

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem conv_step (hp : p.Prime) (hg : f₂ 1=1)
    (he : ∀ i, f₂ (p^(i+1))=f₂ p*f₂ (p^i)) (f₁ : AF) (k : ℕ) :
    (f₁*f₂) (p^(k+1)) = f₁ (p^(k+1)) + f₂ p*(f₁*f₂) (p^k) := by
  rw [conv_pow hp,conv_pow hp,sum_range_succ,tsub_self,pow_zero,hg,mul_one,add_comm,mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [show k+1-j=k-j+1 by have := mem_range.mp hj;omega,he,mul_left_comm]

theorem conv_const (hp : p.Prime) (hg : f₂ 1=1)
    (he : ∀ i, 0 < i → f₂ (p^i)=u) (f₁ : AF) (k : ℕ) :
    (f₁*f₂) (p^(k+1)) = f₁ (p^(k+1)) + u*∑ j∈range (k+1),f₁ (p^j) := by
  rw [conv_pow hp,sum_range_succ,tsub_self,pow_zero,hg,mul_one,add_comm,mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [he _ (by have := mem_range.mp hj;omega),mul_comm]

theorem plus_sign : plus * signOdd = oddId := by
  apply extend_af (plus_mult.mul sign_mult) odd_mult
  intro p k hp hpos
  clear hpos
  induction k with
  | zero => rw [pow_zero,ArithmeticFunction.mul_apply_one,plus_mult.1,sign_one,odd_one,mul_one]
  | succ k ih =>
    rw [conv_step hp sign_one (fun i => by rw [pow_succ',sign_product]),
      ih,plus_pow hp (Nat.succ_pos k),pow_succ',odd_product_af]
    rcases hp.eq_two_or_odd with he|he
    · subst p
      norm_num [odd_apply,sign_res]
    have ho := he
    have hk : oddId (p^k)=1 := by rw [odd_apply,if_pos (Nat.odd_iff.mp ((Nat.odd_iff.mpr he).pow))]
    rw [hk,odd_apply,if_pos ho,sign_res]
    split_ifs <;> first | omega | norm_num

theorem dyad_odd : dyad * oddId = allId := by
  apply extend_af (dyad_mult.mul odd_mult) all_mult
  intro p k hp hpos
  clear hpos
  induction k with
  | zero => rw [pow_zero,ArithmeticFunction.mul_apply_one,dyad_mult.1,odd_one,all_mult.1,mul_one]
  | succ k ih =>
    rw [conv_step hp odd_one (fun i => by rw [pow_succ',odd_product_af]),
      ih,dyad_pow hp (Nat.succ_pos k),all_apply (pow_pos hp.pos _),
      all_apply (pow_pos hp.pos _),odd_apply]
    rcases hp.eq_two_or_odd with h|h
    · subst p;norm_num
    split_ifs <;> first | omega | norm_num

end
end A262954.LogMean

