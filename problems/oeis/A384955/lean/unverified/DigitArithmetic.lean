import Near
import Balance

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem doubled_sum (n c : ℕ) (hc : c ≤ 1) :
    decimalSum (2*n+c) + 9*decimalTotal fives n = 2*decimalSum n+c := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      interval_cases c <;> decide +kernel
    · let d := n%10
      have hd : d < 10 := Nat.mod_lt _ (by decide)
      have hq : (2*n+c)/10 = 2*(n/10)+d/5 := by dsimp [d]; omega
      have hh := ih (n/10) (by omega) (d/5) (by omega)
      rw [decimalSum_step (2*n+c), hq, decimalSum_step n, decimalTotal_step fives rfl n]
      change _ + 9*(d/5+decimalTotal fives (n/10)) = 2*(d+decimalSum (n/10))+c
      have hr : (2*n+c)%10 + 10*(d/5) = 2*d+c := by dsimp [d]; omega
      omega

def oddDigit (d : ℕ) := d%2

theorem quintuple_sum (n c : ℕ) (hc : c ≤ 4) :
    2*decimalSum (5*n+c) = decimalSum n+9*decimalTotal oddDigit n+2*c := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      interval_cases c <;> decide +kernel
    · let d := n%10
      have hd : d < 10 := Nat.mod_lt _ (by decide)
      have hq : (5*n+c)/10 = 5*(n/10)+d/2 := by dsimp [d]; omega
      have hh := ih (n/10) (by omega) (d/2) (by omega)
      rw [decimalSum_step (5*n+c), hq, decimalSum_step n, decimalTotal_step oddDigit rfl n]
      change 2*_ = d+decimalSum (n/10)+9*(d%2+decimalTotal oddDigit (n/10))+2*c
      have hr : (5*n+c)%10 + 10*(d/2) = 5*d+c := by dsimp [d]; omega
      omega

theorem valuation_fives (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (factorialProduct ds).factorization 5 = total fives ds := by
  induction ds with
  | nil => simp [factorialProduct,total]
  | cons d ds ih =>
    have hb := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have he : d.factorial.factorization 5 = fives d := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [factorialProduct,List.map_cons,List.prod_cons,Nat.factorization_mul
      d.factorial_ne_zero (denominator_pos ds).ne',Finsupp.add_apply,total,List.sum_cons] at hb ⊢
    rw [hb,he]

theorem fixed_doubled_sum {n : ℕ} (hn : a n = n) :
    4*decimalSum (2*n) + decimalSum n =
      9*(Nat.digits 5 (decimalSum n)).sum + 36*n.factorization 5 := by
  let s := decimalSum n
  have he : n*factorialProduct (Nat.digits 10 n) = s.factorial := fixed_product hn
  have h0 : n ≠ 0 := by rintro rfl; simp [a] at hn
  have hv := congrArg (fun z : ℕ => z.factorization 5) he
  have hD : factorialProduct (Nat.digits 10 n) ≠ 0 := (denominator_pos _).ne'
  rw [Nat.factorization_mul h0 hD,Finsupp.add_apply,
    valuation_fives _ (fun _ hx => Nat.digits_lt_base (by decide) hx)] at hv
  have hb := Nat.sub_one_mul_factorization_factorial (n := s) Nat.prime_five
  have hl := Nat.digit_sum_le 5 s
  have hd := doubled_sum n 0 (by decide)
  simp only [Nat.add_zero] at hd
  change decimalSum (2*n)+9*total fives (Nat.digits 10 n) = 2*s at hd
  change 4*decimalSum (2*n)+s = 9*(Nat.digits 5 s).sum+36*n.factorization 5
  omega

set_option maxRecDepth 4096 in
theorem nine_ones_drop : decimalSum (144 : ℕ).factorial = 1017 ∧
    decimalSum (153 : ℕ).factorial = 999 := by decide +kernel

end OMA.DecimalMultinomial
#print axioms OMA.DecimalMultinomial.fixed_doubled_sum
