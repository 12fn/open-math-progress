import AllPositive

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def clear (n R : ℕ) := ∀ p : ℕ, p.Prime → p∣R → ¬adjust n p

def score (n X R : ℕ) := ∑ d∈R.divisors,weight n d*kernel X d

theorem clear.wt (hc : clear n R) (hd : d∣R) : weight n d = signOdd d := by
  by_cases h : d=0
  · simp [h]
  rw [(wt_mult n).multiplicative_factorization _ h,
    sign_mult.multiplicative_factorization _ h,Finsupp.prod,Finsupp.prod]
  refine prod_congr rfl fun p hp => ?_
  have hv := Nat.mem_primeFactors.mp hp
  rw [wt_apply hv.1 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)),
    if_neg (hc p hv.1 (hv.2.1.trans hd)),sign_pow]

theorem clear.score_eq (hc : clear n R) (hR : R%8=1) (X : ℕ) :
    score n X R = (sigma 1 R:ℝ)*(log X+eulerMascheroniConstant-log R/2) := by
  have h : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,h.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 h.ne'
  let f (d : ℕ) := weight n d*kernel X d
  have hh : score n X R = ∑ d∈R.divisors,f (R/d) := by
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    rw [hv d hd]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
  rw [two_mul]
  conv_lhs => rhs;rw [hh]
  rw [score,← sum_add_distrib,sigma,Int.cast_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have ho : R%2=1 := by omega
  have hp := Nat.pos_of_dvd_of_pos hd' h
  have hq := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd') h
  have hs : log (R:ℝ) = log (d:ℝ)+log (↑(R/d:ℕ):ℝ) := by
    rw [← log_mul (by positivity) (by positivity),← Nat.cast_mul,Nat.mul_div_cancel' hd']
  dsimp only [f,kernel]
  rw [hc.wt hd',hc.wt (Nat.div_dvd_of_dvd hd'),sign_apply,sign_apply,
    if_pos (odd_dvd ho hd'),if_pos (odd_dvd ho (Nat.div_dvd_of_dvd hd')),
    Straight.complement_chi hR hd',hs]
  ring

end
end A262954.LogMean

