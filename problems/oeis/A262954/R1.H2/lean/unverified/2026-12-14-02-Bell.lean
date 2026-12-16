import LocalEst
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

theorem tau_at (hp : p.Prime) (k : ℕ) : LogBound.tau (p^k) = k+1 := by
  rw [LogBound.tau,Nat.divisors_prime_pow hp,card_map,card_range,Nat.cast_add,Nat.cast_one]

theorem tau_coprime (hc : a.Coprime b) :
    LogBound.tau (a*b)=LogBound.tau a * LogBound.tau b := by
  rw [LogBound.tau,hc.card_divisors_mul,Nat.cast_mul];rfl

theorem shift_bell (hm : 0 < m) (z : ℝ) :
    LogBound.tau m * bell (z-61/250*Real.log m) ≤
      ∑ d ∈ m.divisors, LogBound.tau d * bell (z-Real.log d) := by
  induction m using Nat.recOnPrimeCoprime generalizing z with
  | zero => omega
  | prime_pow p k hp =>
    rw [Nat.sum_divisors_prime_pow hp]
    simp only [tau_at hp,Nat.cast_pow,Real.log_pow,← mul_assoc]
    exact local_est k z (Real.log_nonneg (by exact_mod_cast hp.one_le))
  | coprime a b ha hb hc ih ij =>
    have ha' : 0<a := by omega
    have hb' : 0<b := by omega
    rw [Local.divisor_product hc,tau_coprime hc,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    calc
      _ = LogBound.tau b * (LogBound.tau a *
        bell (z-61/250*Real.log b-61/250*Real.log a)) := by
          rw [show z-61/250*(Real.log a+Real.log b) =
            z-61/250*Real.log b-61/250*Real.log a by ring];ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (ih ha' _) (LogBound.tau_pos _)).trans
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        have hi' := (Nat.mem_divisors.mp hi).1
        have pi := Nat.pos_of_dvd_of_pos hi' ha'
        rw [mul_left_comm,sub_right_comm]
        apply (mul_le_mul_of_nonneg_left (ij hb' _) (LogBound.tau_pos _)).trans
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        have hj' := (Nat.mem_divisors.mp hj).1
        have pj := Nat.pos_of_dvd_of_pos hj' hb'
        rw [tau_coprime (Nat.Coprime.of_dvd hi' hj' hc),Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity),← sub_sub, mul_assoc]

end
end A262954.Window
