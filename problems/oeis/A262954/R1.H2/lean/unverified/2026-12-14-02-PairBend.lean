import PairRamp

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}

def incline (X A B : ℕ) := (log X-log A)*(log X-log B)/2

theorem Ladder.square (w : Ladder X A B Y) (d : ℕ) :
    (log X-log d)^2/4-(log A-log d)^2/4-(log B-log d)^2/4+
      (log Y-log d)^2/4 = incline X A B := by
  rw [show log Y=log A+log B-log X by linarith only [w.logs],incline]
  ring

theorem Ladder.bend_pair (w : Ladder X A B Y) (hd : 0<d) (hq : 0<q) (hr : d*q=R) :
    |bend X A B Y d+bend X A B Y q-incline X A B| ≤ 2*loss (X*Y) R := by
  have hy := w.pos
  have hb := hy.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  rw [bend,bend,← w.square d,abs_le]
  constructor <;> linarith only [abs_le.mp (ramp_pair hx hy hd hq rfl hr),
    abs_le.mp (ramp_pair ha hb hd hq w.eq.symm hr),
    abs_le.mp (ramp_pair hb ha hd hq ((mul_comm _ _).trans w.eq.symm) hr),
    abs_le.mp (ramp_pair hy hx hd hq (mul_comm _ _) hr)]

def bendScore (X A B Y R : ℕ) :=
    ∑ d∈R.divisors, signOdd d * bend X A B Y d

theorem score_pair (hr : R%8=1) (X A B Y : ℕ) :
    2*bendScore X A B Y R - (sigma 1 R:ℝ) * incline X A B =
    ∑ d∈R.divisors, signOdd d * (bend X A B Y d+bend X A B Y (R/d)-incline X A B) := by
  have hp : 0<R := by omega
  have hh : bendScore X A B Y R =
      ∑ d∈R.divisors, signOdd d * bend X A B Y (R/d) := by
    have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hp.ne'⟩
    have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
      Nat.div_div_self (Nat.mem_divisors.mp hd).1 hp.ne'
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    have ho : R%2=1 := by omega
    rw [hv d hd,sign_apply,sign_apply,if_pos (odd_dvd ho hd'),
      if_pos (odd_dvd ho (Nat.div_dvd_of_dvd hd')),Straight.complement_chi hr hd']
  rw [two_mul]
  conv_lhs => lhs;rhs;rw [hh]
  rw [bendScore,sigma,Int.cast_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [sign_apply,if_pos (odd_dvd (by omega : R%2=1) (Nat.mem_divisors.mp hd).1)]
  ring

end
end A262954.LogMean

