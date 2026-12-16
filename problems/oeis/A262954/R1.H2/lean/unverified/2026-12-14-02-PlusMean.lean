import ClassTest

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

theorem avg_plus_nn (n : ℕ) : 0≤avg plus n :=
  by unfold avg; exact sum_nonneg fun _ _ => div_nonneg (plus_nn _) (by positivity)

theorem avg_plus_log (hn : 1≤n) : avg plus n ≤ log n + tot plus n/n := by
  induction n,hn using Nat.le_induction with
  | base => simp [avg,tot]
  | succ n hn ih =>
    have hp : (0:ℝ)<n := by exact_mod_cast hn
    have hh := log_le_sub_one_of_pos (show 0<(n:ℝ)/↑(n+1:ℕ) by positivity)
    rw [log_div hp.ne' (by positivity)] at hh
    have ht : tot plus n*((1:ℝ)/n-1/↑(n+1:ℕ)) ≤ n*(1/(n:ℝ)-1/↑(n+1:ℕ)) :=
      mul_le_mul_of_nonneg_right (plus_bound n) (sub_nonneg.mpr
        (one_div_le_one_div_of_le hp (by exact_mod_cast Nat.le_succ n)))
    rw [mul_sub,mul_sub,mul_one_div,mul_one_div,mul_one_div,mul_one_div,div_self hp.ne'] at ht
    rw [avg_next,tot_next,add_div]
    linarith only [ih,ht,hh]

theorem avg_plus_max (hx : 1≤X) (hn : n≤X) : avg plus n ≤ 1+log X := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [avg,h];linarith [log_nonneg (show (1:ℝ)≤X by exact_mod_cast hx)]
  have hh := (div_le_one (by positivity : (0:ℝ)<n)).mpr (plus_bound n)
  exact (avg_plus_log h).trans (by
    linarith [log_le_log (show (0:ℝ)<n by positivity) (Nat.cast_le.mpr hn)])

theorem unram_modulus (n d : ℕ) :
    |unram n d| ≤ (surplus n*plus) d := by
  have he : surplus n*base = unram n := by
    rw [surplus,mul_assoc,mul_comm plus,base_inv,mul_one]
  rw [← he,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun z _ => by rw [abs_mul,abs_of_nonneg (surplus_nn _ _),base_abs]

def potential (n X : ℕ) := ∑ d∈Icc 1 X, |unram n d|/d

theorem potential_upper (hx : 0<X) (n : ℕ) :
    potential n X ≤ reserve n X*(1+log X) := by
  apply le_trans (b:=avg (surplus n*plus) X)
  · exact sum_le_sum fun d _ => div_le_div_of_nonneg_right (unram_modulus n d)
      (Nat.cast_nonneg d)
  rw [avg_conv,reserve,avg,sum_mul]
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (avg_plus_max hx (Nat.div_le_self _ _))
    (div_nonneg (surplus_nn n d) (by positivity))

end
end A262954.LogMean

