import WtScore

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem second_difference (hp : p.Prime) (hd : 0<d) (X : ℕ) :
    kernel X d - 2*kernel X (p*d)+kernel X (p^2*d) = 0 := by
  have ht := hp.pos
  unfold kernel
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  ring

theorem adjust_column (hp : p.Prime) (ha : adjust n p) (hd : 0<d) (hc : p.Coprime d)
    (hk : 2≤k) (X : ℕ) :
    ∑ j∈range (k+1), weight n (p^j*d)*kernel X (p^j*d)=0 := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [sum_range_succ,sum_range_succ,sum_range_one,pow_zero,one_mul,
      (wt_mult n).map_mul_of_coprime (hc.pow_left 1),
      (wt_mult n).map_mul_of_coprime (hc.pow_left 2),wt_apply hp (by decide : 0<1),
      wt_apply hp (by decide : 0<2),if_pos ha,if_pos ha]
    norm_num [cutCoeff]
    linear_combination weight n d * second_difference hp hd X
  | succ k hk ih =>
    rw [sum_range_succ,ih,(wt_mult n).map_mul_of_coprime (hc.pow_left _),
      wt_apply hp (Nat.succ_pos _),if_pos ha,cutCoeff,if_neg (by omega),if_neg (by omega)]
    ring

theorem score_zero (hp : p.Prime) (ha : adjust n p) (hd : p^2∣R) (hr : 0<R) (X : ℕ) :
    score n X R=0 := by
  let k := R.factorization p
  let m := R/p^k
  have hk : 2≤k := (hp.pow_dvd_iff_le_factorization hr.ne').mp hd
  have hc : p.Coprime m := Nat.coprime_ordCompl hp hr.ne'
  have he : p^k*m=R := Nat.ordProj_mul_ordCompl_eq_self R p
  have hm : 0 < m := Nat.pos_of_mul_pos_left (he.symm ▸ hr : 0<p^k*m)
  rw [score,← he,Local.divisor_product (hc.pow_left k),sum_comm]
  apply sum_eq_zero
  intro d hd
  rw [Nat.sum_divisors_prime_pow hp]
  have h := (Nat.mem_divisors.mp hd).1
  exact adjust_column hp ha (Nat.pos_of_dvd_of_pos h hm) (hc.of_dvd_right h) hk X

theorem common_square (hp : p.Prime) (ha : adjust n p) (h : p∣R)
    (he : R+8*x^4=8*n+1) : p^2∣R := by
  have h₂ : p≠2 := by have := ha.1;omega
  have hm : p∣8*n+1 := (dvd_pow_self _ (by decide : 2≠0)).trans ha.2
  have hv : 8*x^4 ≡ 8*n+1 [MOD p] := by
    rw [← he]
    simpa using ((Nat.modEq_zero_iff_dvd.mpr h).symm.add_right (8*x^4))
  have hx := Wide.root_zero hp h₂ (dvd_refl _) hm hv
  have h₁ : p^2∣8*x^4 := dvd_mul_of_dvd_right
    ((pow_dvd_pow p (by decide : 2≤4)).trans (pow_dvd_pow_of_dvd hx 4)) _
  exact (Nat.dvd_add_iff_left h₁).mpr (by rw [he]; exact ha.2)

end
end A262954.LogMean

